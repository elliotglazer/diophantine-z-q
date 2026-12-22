const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const {EventEmitter} = require('node:events');
const {reportedReuse, snapshot, observe, replayStarted, runUpload, MAX_FILE_BYTES, MAX_UPLOADS, INTERVAL_MS} = require('./progress.cjs');
function fixture(t) {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), 'kernel-progress-test-'));
  t.after(() => fs.rmSync(root, {recursive:true, force:true}));
  const source = path.join(root, 'source'); fs.mkdirSync(source);
  return {root, source, dest: n => path.join(root, 'chunk-'+n)};
}
test('first five captures fit in one minute excluding upload time, then return to normal',async t=>{
  let elapsed=0;
  t.mock.method(Date,'now',()=>elapsed);
  const calls=[];
  await observe(async(sequence,final)=>{calls.push([sequence,elapsed,final]);},
    ()=>elapsed>=180000,{sleep: async ms=>{elapsed+=ms;}});
  assert.deepEqual(calls,[[1,0,false],[2,15000,false],[3,30000,false],[4,45000,false],
    [5,60000,false],[6,180000,true]]);
});
test('first replay sample wakes the observer once after a long build',async t=>{
  let now=0;
  t.mock.method(Date,'now',()=>now);
  const calls=[];
  await observe(async (n,last)=>calls.push([now,last]),()=>now>=2701000,{
    auditSample:()=>now>=2430123,sleep:async ms=>{now+=ms;}
  });
  assert.deepEqual(calls.slice(-13),[[2340000,false],
    ...Array.from({length:11},(_,i)=>[2431000+15000*i,false]),[2701000,true]]);
});
test('six hours with a replay burst still allow the final upload under the cap',async t=>{
  let now=0;
  t.mock.method(Date,'now',()=>now);
  const calls=[];
  // Instant uploads and a replay one poll after a regular capture.
  await observe(async (n,last)=>calls.push([n,now,last]),()=>now>=21600000,{
    auditSample:()=>now>=2341000,sleep:async ms=>{now+=ms;}
  });
  assert.deepEqual(calls.at(-1),[195,21600000,true]);
  assert.ok(calls.length < MAX_UPLOADS);
});
test('a replay at the normal deadline is included without a duplicate',async t=>{
  let now=0;
  t.mock.method(Date,'now',()=>now);
  const calls=[];
  await observe(async (n,last)=>calls.push([now,last]),()=>now>=199000,{
    auditSample:()=>now>=180000,sleep:async ms=>{now+=ms;}
  });
  assert.deepEqual(calls.slice(-4),[[60000,false],[180000,false],[195000,false],[199000,true]]);
});
test('diagnostic probe errors keep the original cadence',async t=>{
  let now=0;
  t.mock.method(Date,'now',()=>now);
  const calls=[];
  await observe(async (n,last)=>calls.push([now,last]),()=>now>=182000,{
    auditSample:()=>{throw new Error('no stream');},sleep:async ms=>{now+=ms;}
  });
  assert.deepEqual(calls.slice(-3),[[60000,false],[180000,false],[182000,true]]);
});
test('slow uploader cannot overlap, and the global cap applies during replay',async t=>{
  let now=0,active=0,peak=0;
  t.mock.method(Date,'now',()=>now);
  const calls=[];
  await observe(async (n,last)=>{
    calls.push(now);
    peak=Math.max(++active,peak);
    now+=11000;
    await Promise.resolve();
    active--;
  },()=>false,{maxUploads:7,auditSample:()=>now>=110000,sleep:async ms=>{now+=ms;}});
  assert.deepEqual(calls,[0,26000,52000,78000,104000,115000,141000]);
  assert.equal(peak,1);
});
test('only nonempty replay sample files signal startup',t=>{
  const f=fixture(t);
  const file=path.join(f.source,'kernel-audit-memory.jsonl');
  assert.equal(replayStarted(f.source),false);
  fs.writeFileSync(path.join(f.source,'kernel-audit.log'),'ignored');
  fs.writeFileSync(file,'');
  assert.equal(replayStarted(f.source),false);
  fs.writeFileSync(file,'{"step":1');
  assert.equal(replayStarted(f.source),true);
  const partial=snapshot(f.source,f.dest(1),{},{});
  assert.deepEqual(partial.manifest.files,[]);
  fs.appendFileSync(file,'}\n');
  const complete=snapshot(f.source,f.dest(2),partial.next,{});
  assert.deepEqual(complete.manifest.files.map(x=>x.name),['kernel-audit-memory.jsonl']);
  fs.unlinkSync(file);
  fs.mkdirSync(file);
  assert.equal(replayStarted(f.source),false);
});
test('stop still wins when a replay sample arrives at the same poll',async t=>{
  let now=0;
  t.mock.method(Date,'now',()=>now);
  const calls=[];
  await observe(async (n,final)=>calls.push([now,final]),()=>now>=80000,{
    auditSample:()=>now>=80000,sleep:async ms=>{now+=ms;}
  });
  assert.deepEqual(calls.slice(-2),[[60000,false],[80000,true]]);
});
test('failed early upload keeps a single schedule and stop remains prompt',async t=>{
  let now=0;
  t.mock.method(Date,'now',()=>now);
  const calls=[];
  await observe(async (n,final)=>{
    calls.push([now,final]);
    if(n===6)throw new Error('simulated upload failure');
  },()=>now>=99000,{auditSample:()=>now>=80000,sleep:async ms=>{now+=ms;}});
  assert.deepEqual(calls.slice(-3),[[80000,false],[95000,false],[99000,true]]);
});
test('preparation result is diagnostic only, with no raw driver fields',t=>{
  const f=fixture(t), dir=path.join(f.root,'kernel-main-reuse');
  fs.mkdirSync(dir);
  const file=path.join(dir,'prepared.json');
  for (const status of ['cold','restored']) {
    for (const has_context of [true,false]) {
      fs.writeFileSync(file,JSON.stringify({schema:'kernel-build-driver/v1',has_context,
        workspace:'private path',result:{status,detail:'private error',modules:['private module']}}));
      assert.deepEqual(reportedReuse(f.root),{status,has_context});
    }
  }
});
test('unavailable or malformed driver data cannot interrupt observation',t=>{
  const f=fixture(t), dir=path.join(f.root,'kernel-main-reuse');
  const unknown={status:'unknown'};
  assert.deepEqual(reportedReuse(f.root),unknown);
  fs.mkdirSync(dir);
  const file=path.join(dir,'prepared.json');
  for(const value of ['','{','null','{}','x'.repeat(4*1024*1024+1),
    JSON.stringify({schema:'other',has_context:true,result:{status:'cold'}}),
    JSON.stringify({schema:'kernel-build-driver/v1',has_context:'raw',result:{status:'cold'}}),
    JSON.stringify({schema:'kernel-build-driver/v1',has_context:true,result:{status:'raw'}})]) {
    fs.writeFileSync(file,value);
    assert.deepEqual(reportedReuse(f.root),unknown);
  }
});
test('refuse a link in place of prepared.json', {skip:process.platform==='win32'},t=>{
  const f=fixture(t), dir=path.join(f.root,'kernel-main-reuse');
  fs.mkdirSync(dir);
  const outside=path.join(f.root,'other');
  fs.writeFileSync(outside,JSON.stringify({schema:'kernel-build-driver/v1',has_context:true,result:{status:'cold'}}));
  fs.symlinkSync(outside,path.join(dir,'prepared.json'));
  assert.deepEqual(reportedReuse(f.root),{status:'unknown'});
});
test('observer uploads during the job, then a final chunk when stopped',async()=>{
  let stop=false;const calls=[];
  await observe(async(sequence,final)=>{calls.push(final);if(sequence===2)stop=true;},()=>stop,{intervalMs:5,pollMs:1});
  assert.deepEqual(calls,[false,false,true]);
});
test('failed uploads do not overlap or prevent later diagnostic attempts',async()=>{
  let stop=false,calls=0,active=0,peak=0;
  await observe(async()=>{active++;peak=Math.max(peak,active);calls++;
    await new Promise(r=>setTimeout(r,1));active--;if(calls===2)stop=true;throw new Error('offline');},
    ()=>stop,{intervalMs:5,pollMs:1});
  assert.equal(peak,1);assert.equal(calls,3);
});
test('observer limits remote operations independently of kernel execution',async()=>{
  let calls=0;await observe(async()=>{calls++;},()=>false,{intervalMs:1,pollMs:1,maxUploads:2});
  assert.equal(calls,2);assert.ok(MAX_UPLOADS+10<500);assert.equal(INTERVAL_MS,120000);
});
test('upload subprocess is killed after a bounded timeout', async () => {
  const child=new EventEmitter(); let killed;
  child.kill = signal => {killed=signal; setImmediate(()=>child.emit('exit',null,signal));};
  assert.equal(await runUpload('unused','unused',{spawnImpl:()=>child,timeoutMs:5}),false);
  assert.equal(killed,'SIGKILL');
});
test('only confirmed uploader completion is successful', async () => {
  for (const code of [0,1]) {
    const child=new EventEmitter(); child.kill=()=>{};
    setImmediate(()=>child.emit('exit',code,null));
    assert.equal(await runUpload('unused','unused',{spawnImpl:()=>child,timeoutMs:100}),code===0);
  }
});
test('complete JSONL chunks have exact ranges and do not consume an unfinished line', t => {
  const f=fixture(t), name='root-build-memory.jsonl';
  fs.writeFileSync(path.join(f.source,name),'{"n":1}\n{"n":');
  const first=snapshot(f.source,f.dest(1),{}, {run_id:'123',checkout_sha:'a'.repeat(40)});
  assert.equal(fs.readFileSync(path.join(f.dest(1),name),'utf8'),'{"n":1}\n');
  assert.equal(first.next[name],8); assert.equal(first.manifest.acceptance,false);
  assert.equal(first.manifest.files[0].remaining_bytes,5);
  fs.appendFileSync(path.join(f.source,name),'2}\n');
  const second=snapshot(f.source,f.dest(2),first.next,{});
  assert.equal(fs.readFileSync(path.join(f.dest(2),name),'utf8'),'{"n":2}\n');
  assert.equal(second.manifest.files[0].start,8);
  const retry=snapshot(f.source,f.dest(3),first.next,{});
  assert.equal(retry.manifest.files[0].sha256,second.manifest.files[0].sha256);
});
test('the isolated search has its own bounded diagnostics and no raw log',t=>{
  const f=fixture(t);
  const allowed=['search-build-memory.jsonl','search-build-resource-usage.txt','search-build-timing.json'];
  for(const name of [...allowed,'search-build.log','search-build-env.json','search-build-other-memory.jsonl'])
    fs.writeFileSync(path.join(f.source,name),'{}\n');
  const first=snapshot(f.source,f.dest(1),{},{});
  assert.deepEqual(first.manifest.files.map(row=>row.name),allowed);
  fs.writeFileSync(path.join(f.source,'root-build-memory.jsonl'),'{}\n');
  const second=snapshot(f.source,f.dest(2),first.next,{});
  assert.deepEqual(second.manifest.files.map(row=>row.name),['root-build-memory.jsonl',...allowed.slice(1)]);
  assert.equal(second.manifest.acceptance,false);
});
test('partial sample never appears in an artifact',t=>{
  const f=fixture(t); fs.writeFileSync(path.join(f.source,'kernel-audit-memory.jsonl'),'{"unfinished":');
  assert.equal(snapshot(f.source,f.dest(1),{},{}).manifest.files.length,0);
});
test('bounded chunks declare the unuploaded remainder',t=>{
  const f=fixture(t), name='root-build-memory.jsonl';
  fs.writeFileSync(path.join(f.source,name),'{}\n'.repeat(MAX_FILE_BYTES));
  const result=snapshot(f.source,f.dest(1),{},{});
  assert.ok(result.manifest.files[0].end<=MAX_FILE_BYTES);
  assert.ok(result.manifest.files[0].remaining_bytes>0);
});
test('file reset is explicit and unrelated files are never selected',t=>{
  const f=fixture(t), name='root-build-memory.jsonl';
  fs.writeFileSync(path.join(f.source,name),'{}\n');
  fs.writeFileSync(path.join(f.source,'audit.json'),'not diagnostic');
  fs.writeFileSync(path.join(f.source,'compile.log'),'not diagnostic');
  const result=snapshot(f.source,f.dest(1),{[name]:999},{});
  assert.equal(result.manifest.files.length,1); assert.equal(result.manifest.files[0].reset,true);
});
test('symlinked inputs are refused', {skip:process.platform==='win32'}, t=>{
  const f=fixture(t); const outside=path.join(f.root,'outside'); fs.writeFileSync(outside,'secret');
  fs.symlinkSync(outside,path.join(f.source,'swap-status.json'));
  assert.throws(()=>snapshot(f.source,f.dest(1),{},{}),/Non-regular/);
});
test('workflow keeps ordinary kernel commands even if optional diagnostics fail',()=>{
  const repo=path.resolve(__dirname,'../../..');
  const workflow=fs.readFileSync(path.join(repo,'.github/workflows/kernel-lean.yml'),'utf8');
  const steps=workflow.split(/^      - name: /m).slice(1);
  for(const name of ['Install and test optional resource uploader','Start optional resource uploader','Stop optional resource uploader']){
    const step=steps.find(s=>s.startsWith(name));assert.ok(step.includes('continue-on-error: true'));
  }
  assert.ok(steps.find(s=>s.startsWith('Build all kernel modules')).includes('python -B scripts/check_kernel.py --phase build'));
  assert.ok(steps.find(s=>s.startsWith('Replay all kernel proofs')).includes('python -B scripts/check_kernel.py --phase audit --base-report build/kernel-ci/base-audit.json'));
  assert.ok(steps.find(s=>s.startsWith('Replay all kernel proofs')).includes("LEAN_NUM_THREADS: '1'"));
  for(const name of ['Build all kernel modules','Replay all kernel proofs']){
    const step=steps.find(s=>s.startsWith(name));assert.ok(!step.includes('progress_start'));assert.ok(!step.includes('continue-on-error'));
  }
  assert.ok(workflow.includes('Periodic resource uploads unavailable.'));
  assert.ok(workflow.includes('node --test .github/actions/kernel-progress/progress.test.cjs'));
});
test('only the disposable upload child imports the locked artifact client',()=>{
  for(const file of ['index.cjs','observer.cjs','progress.cjs']){
    const text=fs.readFileSync(path.join(__dirname,file),'utf8');
    for(const match of text.matchAll(/require\(['"]([^'"]+)['"]\)/g))
      assert.ok(match[1].startsWith('node:') || match[1]==='./progress.cjs',file+': '+match[1]);
  }
  const contract=JSON.parse(fs.readFileSync(path.resolve(__dirname,'../../../KERNEL_CONTRACT.json'),'utf8'));
  for(const file of ['index.cjs','observer.cjs','progress.cjs','upload.cjs','package-lock.json'])
    assert.ok(contract.files['.github/actions/kernel-progress/'+file]);
});
test('upload child receives only staging paths and no workflow command files',async()=>{
  const child=new EventEmitter();child.kill=()=>{};let captured;
  const result=runUpload('/temporary/snapshot','kernel-progress-1-001',{spawnImpl:(exe,args,options)=>{
    captured={args,options};setImmediate(()=>child.emit('exit',0,null));return child;}});
  assert.equal(await result,true);assert.equal(captured.options.cwd,'/temporary/snapshot');
  assert.equal(captured.options.env.GITHUB_WORKSPACE,'/temporary/snapshot');
  assert.equal(captured.options.env.ACTIONS_ARTIFACT_UPLOAD_CONCURRENCY,'1');
  for(const key of ['GITHUB_ENV','GITHUB_OUTPUT','GITHUB_PATH','GITHUB_STATE','GITHUB_STEP_SUMMARY'])
    assert.equal(captured.options.env[key],undefined);
});

test('separate start and stop steps preserve an uploaded chunk while a kernel stand-in runs',async t=>{
  const {spawn,spawnSync}=require('node:child_process');
  const root=fs.mkdtempSync(path.join(os.tmpdir(),'kernel-observer-integration-'));
  const workspace=path.join(root,'workspace'), action=path.join(root,'action'), remote=path.join(root,'remote');
  for(const dir of [workspace,action,remote])fs.mkdirSync(dir);
  for(const file of ['index.cjs','observer.cjs','progress.cjs'])fs.copyFileSync(path.join(__dirname,file),path.join(action,file));
  fs.writeFileSync(path.join(action,'upload.cjs'),`
    const fs=require('node:fs'),path=require('node:path');
    const [directory,name]=process.argv.slice(2);
    if(process.env.GITHUB_ENV)throw new Error('command-file credential leaked');
    fs.copyFileSync(path.join(directory,'manifest.json'),path.join(process.env.TEST_REMOTE_DIR,name+'.json'));
  `);
  for(const args of [['init','-q',workspace],['-C',workspace,'-c','user.name=Fixture','-c','user.email=fixture@example.invalid','commit','--allow-empty','-qm','fixture']]){
    const result=spawnSync('git',args,{encoding:'utf8'});assert.equal(result.status,0,result.stderr);
  }
  fs.mkdirSync(path.join(workspace,'build/kernel-ci'),{recursive:true});
  fs.writeFileSync(path.join(workspace,'build/kernel-ci/root-build-memory.jsonl'),'{}\n');
  const envFile=path.join(root,'env'),summary=path.join(root,'summary');
  fs.writeFileSync(envFile,'');fs.writeFileSync(summary,'');
  const env={...process.env,INPUT_MODE:'start',GITHUB_WORKSPACE:workspace,RUNNER_TEMP:fs.realpathSync(root),
    GITHUB_RUN_ATTEMPT:'1',GITHUB_RUN_ID:'123',GITHUB_SHA:'a'.repeat(40),GITHUB_ENV:envFile,
    GITHUB_STEP_SUMMARY:summary,TEST_REMOTE_DIR:remote};
  const reuse=path.join(root,'kernel-main-reuse');
  fs.mkdirSync(reuse);
  fs.writeFileSync(path.join(reuse,'prepared.json'),JSON.stringify({schema:'kernel-build-driver/v1',
    has_context:true,result:{status:'cold',detail:'not for upload'}}));
  const kernel=spawn(process.execPath,['-e','setInterval(()=>{},1000)'],{stdio:'ignore'});
  let observerDirectory;
  t.after(async()=>{
    kernel.kill('SIGKILL');
    if(observerDirectory&&fs.existsSync(observerDirectory))fs.writeFileSync(path.join(observerDirectory,'stop'),'');
    await new Promise(r=>setTimeout(r,1500));fs.rmSync(root,{recursive:true,force:true});
  });
  const started=spawnSync(process.execPath,[path.join(action,'index.cjs')],{cwd:workspace,env,encoding:'utf8',timeout:10000});
  assert.equal(started.status,0,started.stderr);
  observerDirectory=fs.readFileSync(envFile,'utf8').trim().split('=',2)[1];
  for(let i=0;i<100&&!fs.readdirSync(remote).length;i++)await new Promise(r=>setTimeout(r,50));
  assert.ok(fs.readdirSync(remote).length);assert.equal(kernel.exitCode,null);
  const first=JSON.parse(fs.readFileSync(path.join(remote,fs.readdirSync(remote)[0]),'utf8'));
  assert.deepEqual(first.reported_reuse,{status:'cold',has_context:true});
  assert.equal(first.acceptance,false);
  assert.equal(JSON.stringify(first).includes('not for upload'),false);
  assert.equal(first.files[0].name,'root-build-memory.jsonl');assert.equal(first.acceptance,false);
  const stopped=spawnSync(process.execPath,[path.join(action,'index.cjs')],{cwd:workspace,
    env:{...env,INPUT_MODE:'stop',KERNEL_PROGRESS_DIR:observerDirectory},encoding:'utf8',timeout:10000});
  assert.equal(stopped.status,0,stopped.stderr);
  assert.equal(kernel.exitCode,null,'Stopping telemetry must not stop the kernel command');
  assert.equal(JSON.parse(fs.readFileSync(path.join(workspace,'build/kernel-ci/periodic-upload-status.json'),'utf8')).observer_finished,true);
});
