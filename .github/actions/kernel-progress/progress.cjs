const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const {spawn} = require('node:child_process');

const INTERVAL_MS = 120_000;
const EARLY_INTERVAL_MS = 15_000;
const BUILD_UPDATES = 4;
const REPLAY_UPDATES = 10;
const UPLOAD_TIMEOUT_MS = 45_000;
const MAX_UPLOADS = 200; // At most 200 across the job, below the job's 500 limit.
const MAX_FILE_BYTES = 2 * 1024 * 1024;
const MAX_CHUNK_BYTES = 8 * 1024 * 1024;
const allowed = /^(?:(?:search-build|root-build|modules-\d+|kernel-audit)-(?:memory\.jsonl|timing\.json|resource-usage\.txt)|swap-status\.json|build-complete\.json)$/;

// An early runner loss can prevent the final reuse-evidence upload. Record
// only a fixed vocabulary in the diagnostic manifest. No paths, messages,
// input lists, environment data or credentials are copied from the driver.
function reportedReuse(runnerTemp) {
  const unknown = {status: 'unknown'};
  try {
    const dir = path.join(fs.realpathSync(runnerTemp), 'kernel-main-reuse');
    const file = path.join(dir, 'prepared.json');
    if (!fs.lstatSync(dir).isDirectory() || !fs.lstatSync(file).isFile()) return unknown;
    const fd = fs.openSync(file, fs.constants.O_RDONLY | (fs.constants.O_NOFOLLOW || 0));
    try {
      const info = fs.fstatSync(fd);
      if (!info.isFile() || !info.size || info.size > 4 * 1024 * 1024) return unknown;
      const bytes = Buffer.alloc(info.size);
      if (fs.readSync(fd, bytes, 0, info.size, 0) !== info.size) return unknown;
      const state = JSON.parse(bytes.toString('utf8'));
      if (state?.schema !== 'kernel-build-driver/v1' || typeof state.has_context !== 'boolean')
        return unknown;
      const status = state.result?.status;
      if (status !== 'cold' && status !== 'restored') return unknown;
      return {status, has_context: state.has_context};
    } finally {
      fs.closeSync(fd);
    }
  } catch {
    return unknown;
  }
}

function snapshot(source, destination, offsets, identity) {
  fs.mkdirSync(destination, {recursive: true});
  const next = {...offsets};
  const rows = [];
  let remaining = MAX_CHUNK_BYTES;
  // Refuse a symlinked output directory. Upload only named diagnostic files.
  if (fs.existsSync(source)) {
    if (fs.realpathSync(source) !== path.resolve(source)) throw new Error('Symlinked diagnostic directory');
    for (const name of fs.readdirSync(source).filter(n => allowed.test(n)).sort()) {
      const file = path.join(source, name);
      const info = fs.lstatSync(file);
      if (!info.isFile() || info.isSymbolicLink()) throw new Error('Non-regular diagnostic file');
      const lineStream = name.endsWith('.jsonl');
      const previous = offsets[name] || 0;
      const start = lineStream && previous <= info.size ? previous : 0;
      const wanted = Math.min(info.size - start, MAX_FILE_BYTES, remaining);
      if (wanted <= 0) continue;
      const descriptor = fs.openSync(file, 'r');
      let data;
      try {
        const buffer = Buffer.alloc(wanted);
        data = buffer.subarray(0, fs.readSync(descriptor, buffer, 0, wanted, start));
      } finally { fs.closeSync(descriptor); }
      if (lineStream) data = data.subarray(0, data.lastIndexOf(10) + 1);
      if (!data.length) continue;
      const end = start + data.length;
      fs.writeFileSync(path.join(destination, name), data);
      rows.push({name, start, end, observed_size: info.size,
        remaining_bytes: info.size - end, reset: lineStream && previous > info.size,
        sha256: crypto.createHash('sha256').update(data).digest('hex')});
      next[name] = lineStream ? end : 0;
      remaining -= data.length;
    }
  }
  const manifest = {schema: 'kernel-progress/v1', ...identity,
    captured_at: new Date().toISOString(), acceptance: false,
    description: 'Partial diagnostic evidence only; not a successful build or audit.',
    per_file_byte_limit: MAX_FILE_BYTES, per_chunk_byte_limit: MAX_CHUNK_BYTES, files: rows};
  fs.writeFileSync(path.join(destination, 'manifest.json'), JSON.stringify(manifest, null, 2)+'\n');
  return {next, manifest};
}

function runUpload(directory, name, {spawnImpl = spawn, timeoutMs = UPLOAD_TIMEOUT_MS} = {}) {
  return new Promise(resolve => {
    const env = {...process.env, GITHUB_WORKSPACE: directory,
      ACTIONS_ARTIFACT_UPLOAD_CONCURRENCY: '1', ACTIONS_ARTIFACT_UPLOAD_TIMEOUT_MS: '30000'};
    for (const key of ['GITHUB_ENV','GITHUB_OUTPUT','GITHUB_PATH','GITHUB_STATE','GITHUB_STEP_SUMMARY']) delete env[key];
    const child = spawnImpl(process.execPath, [path.join(__dirname, 'upload.cjs'), directory, name],
      {cwd: directory, stdio: ['ignore', 'inherit', 'inherit'], env});
    let finished = false;
    let timer;
    const finish = result => { if (!finished) {finished = true; clearTimeout(timer); resolve(result);} };
    child.once('error', () => finish(false));
    child.once('exit', (code, signal) => finish(code === 0 && !signal));
    timer = setTimeout(() => {
      console.log('::warning::Resource upload timed out; its completion is unknown. Later chunks use new names.');
      child.kill('SIGKILL');
      finish(false);
    }, timeoutMs);
  });
}

// A file can be empty between open and the first flushed sample. Probe only
// its metadata. The usual snapshot rules still exclude partial JSON lines.
function replayStarted(source) {
  if (!fs.existsSync(source) || fs.realpathSync(source) !== path.resolve(source)) return false;
  const file = path.join(source, 'kernel-audit-memory.jsonl');
  const info = fs.lstatSync(file, {throwIfNoEntry:false});
  return Boolean(info?.isFile() && info.size > 0);
}

async function observe(captureAndUpload, stopping, {
  intervalMs, pollMs = 1000, maxUploads = MAX_UPLOADS, auditSample = () => false,
  sleep = milliseconds => new Promise(resolve => setTimeout(resolve, milliseconds))
} = {}) {
  // The proof replay may start many minutes after the initial build samples.
  // On its first sample, cover the next 150 seconds plus upload time.
  let earlyThrough = BUILD_UPDATES, replaySeen = false;
  function beginReplay(first) {
    if (replaySeen || intervalMs !== undefined) return false;
    try { if (!auditSample()) return false; }
    catch { return false; } // Optional probe, keep the usual cadence on error.
    replaySeen = true;
    earlyThrough = first + REPLAY_UPDATES - 1;
    return true;
  }
  for (let sequence = 1; sequence <= maxUploads; sequence++) {
    const final = stopping();
    if (!final) beginReplay(sequence);
    try { await captureAndUpload(sequence, final); }
    catch (error) { console.log('Resource evidence unavailable: '+error.message); }
    if (final) return;
    const delay = intervalMs ?? (sequence <= earlyThrough ? EARLY_INTERVAL_MS : INTERVAL_MS);
    const deadline = Date.now() + delay;
    while (!stopping() && Date.now() < deadline) {
      if (beginReplay(sequence + 1)) break;
      await sleep(Math.min(pollMs, deadline-Date.now()));
    }
  }
  console.log('Periodic resource upload limit reached; normal final uploads remain.');
}

module.exports = {reportedReuse, snapshot, runUpload, replayStarted, observe, INTERVAL_MS, MAX_UPLOADS,
  MAX_FILE_BYTES, MAX_CHUNK_BYTES};
