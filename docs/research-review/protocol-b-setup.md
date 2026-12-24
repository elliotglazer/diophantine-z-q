# Protocol B setup and test checklist

Status: the owner activated Protocol B for future pull requests on November 13,
2026, America/Los_Angeles. Astra's authenticated readback at 18:57 PST that day
(November 14, 02:57 UTC) observed live mode and the App-pinned requirement.
See the [settings evidence and limits](reviews/activation-2026-11-13/README.md)
and [pre-activation review record](https://github.com/elliotglazer/diophantine-z-q/blob/005b17abfbefd8bee7b34f3bbe8f5aabf872eb1f/docs/research-review/reviews/pre-activation-reviews.md). This is
operator-reported deployment evidence, not a claim that every setup or test
below has been independently demonstrated. The old controller stays retired.

## Identity and credentials

The owner creates a dedicated GitHub App for this gate. Give it only repository
Checks read/write, plus GitHub's mandatory metadata read access, and install it
only on `elliotglazer/diophantine-z-q`. It needs no webhook, code-write permission,
or external server. The retired App identity can instead be reused after
rotating its key, deleting its old keys, removing any other installations and
confirming the old controller cannot use the new key. Do not reuse the retired
controller's key. These setup operations require the owner's authorization.
The dated readback records the App ID and Environment branch restriction; it
does not establish key rotation, other installations, or absence of key copies.

Create a GitHub Environment named `protocol-b`. Restrict its deployment branches
to the default branch, `main`. Do not permit arbitrary branches or tags. Put:

| Type | Name | Value |
|---|---|---|
| Environment variable | `PROTOCOL_B_APP_ID` | The dedicated App's numeric App ID, also its integration ID |
| Environment secret | `PROTOCOL_B_APP_PRIVATE_KEY` | The dedicated App's fresh private key |
| Environment secret | `OPENAI_API_KEY` | Key allowed to call `gpt-6-astra` |
| Environment secret | `ANTHROPIC_API_KEY` | Key allowed to call `claude-fable-5-2` |

Do not put these keys in repository-level secrets. Branch workflows must not be
able to access them. Keep values out of comments, logs and review packets.

`PROTOCOL_B_MODE` and `PROTOCOL_B_TEST_PR` are **repository variables**, not
Environment variables. The job's start condition needs them before GitHub loads
the Environment. They are settings, not secrets.

The workflow uses the official, commit-pinned `actions/create-github-app-token`
action. One token creates the initially blocked review check; a fresh token
finalizes it after the potentially long model review. The action revokes its
tokens at job cleanup. The ordinary workflow token reads sources, posts comments
and requests protected merges and post-merge workflow dispatches. Only the App
token writes the review check. Outside admission uses a separate short-lived
App token to record the spending reservation. The non-secret App ID is passed
from admission to the preparation job, which the workflow file names
`kernel_preflight`; that job has no Environment.
The Actions job is named `Run reviewers and publish App check`. It is distinct
from the App-issued `Protocol B / review` check, or `Protocol B / test review`
in test mode. A green Actions job alone is not App acceptance.

## Review behavior

The review and admission jobs run trusted default-branch code and instructions. Neither checks out
or executes the candidate PR. Both approved models receive pinned source reads
and web tools. Reports record actual returned model IDs, source reads and usage.
There is no fallback model. Unfinished reviews and changed
heads do not pass.

Authors with current write, maintain or admin access keep their existing
automatic review. Outside authors receive the bounded admission process below.
A current write collaborator may still post `/protocol-b review` to request a
round that admission refused. That command permits review; it does not approve
a merge.
Permissions are checked through GitHub's API, not author-association text.

Before review, and again before each model request, the gate reads required
computation checks. A concluded failure blocks further model calls with "fix
failing checks first". Pending checks can run in parallel with a collaborator's
review. An unattended outside review requires every required computation check
to have passed, both before triage and before each full-review model request. A PR
ordinarily gets at most four automatic rounds; the [light profile](#light-profile)
limits qualifying PRs to one paid round before another explicit collaborator
command. Started automatic rounds count even if interrupted. Each start is
saved in the App check, with a pointer on the PR so force-pushing does not lose
the count. Earlier report records locate historical checks; only verified App
records authorize reuse or contribute to the count. Check output records the
number of automatic rounds. A completed review on the same head under identical
workflow and instruction files is reused for automatic events, including
reopen, ready-for-review, and duplicate synchronization events.

A `read_file` lookup returning HTTP 404 produces a tool result identifying the
missing path and pinned revision. For example, a newly added file may be absent
at `base` but readable at `head`. The model can correct the request and continue.
The failed lookup does not count as a source read. Permission errors, server
failures and a missing blob after a successful file lookup still stop the run.

The initially completed `action_required` check says that review has not been
accepted. Finalization replaces that result. Cancellation or a lost runner
therefore leaves a blocked check rather than an indefinitely running one.

A collaborator's complete diff and the exact declaration `No mathematical content changed.`
permit the editorial path. It accepts trailing-whitespace-only Markdown changes
outside policy paths and text-only corrections in the actual root files
`README.md` and `CREDITS.md` when no mathematical or policy terms
trigger escalation. Other changes receive both reviews. This is a conservative
classification rule, not a proof that arbitrary natural language is harmless.
Do not use the declaration to misclassify a change.

### Live admission write test

The `outside_admission` job grants the workflow token `pull-requests: write`
for the intent comment on a pull request, alongside `issues: write`. A live
[restricted-permission probe](https://github.com/elliotglazer/diophantine-z-q/actions/runs/44126443347)
on November 17, 2026 returned HTTP 403 with only `issues: write` and
`pull-requests: read`; it created no comment.

After this workflow is on main, manually dispatch `protocol-b-admission-test.yml`
on `main`. It runs the production `outside_reserve` function in test mode,
posts a real intent comment to closed, unmerged test PR69, creates a neutral
reservation with the dedicated App, and reads both back. It records the source
commit, workflow hash, exact write responses and readbacks in the
`protocol-b-live-admission-test-<run>-<attempt>` artifact. Each write is attempted
once. If a response is uncertain, inspect that run and its records before
starting another test.

The test has its own intent marker and check name, excluded from live quota
accounting and review acceptance. It receives no provider keys, makes no model
calls and cannot merge. It validates the real reservation writes and identity
binding, not outside eligibility, triage or the complete review flow. The
protected environment permits it only from main; no repository mode change
is needed.
A repeat dispatch creates a fresh test intent and neutral reservation on the
same PR; it does not reuse or consume a live slot. Reconcile any uncertain
previous write first. Authorized collaborators may dispatch this main-only
test using the same App trust as the gate, but its distinct test check name
can never satisfy the ruleset's required `Protocol B / review` check.

### Unattended outside reviews

The mechanical stage makes no model call. It requires a complete textual diff,
at most 20 files and 2,000 changed lines, and completed template sections for
Change and scope, Validation and limits, and AI use. It refuses workflow,
script, test, kernel-contract, Lake/toolchain, manuscript, release, policy and
review-record changes. Both sides of a rename are checked. Versioned research
release trees remain protected. New notes eligible for an automatic merge go
under `research/contributions/`. Existing research files require a collaborator's
merge decision. Git entry modes are read at the pinned revision; links,
submodules, missing entries and incomplete trees do not qualify. A refusal identifies its reason and allows a collaborator to
request review explicitly.

The mechanical stage also refuses any change to the Lean project, on either
side of a rename, with the reason `lean_owner_evidence`. The Lean project is
every file under `src/`, `comparator/` and `scripts/lean/` and the root files
`lakefile.toml`, `lake-manifest.json`, `lean-toolchain` and `openai-math.rev`.
A path that is already protected, such as `lean-toolchain` or a file under
`scripts/`, keeps the reason `protected_path`. No hosted runner configured for
this repository builds the Lean project, so an unattended request has no
evidence to offer. The
refusal comes before any allowance is reserved and before the triage call. See
[Owner-attested Lean evidence](#owner-attested-lean-evidence).

For Lean, at most three changed modules qualify. The whole changed source is
read, not only added lines. Kernel/elaboration options beyond `autoImplicit
false`, unsafe or external code, macros, elaborators, initialization, instances,
notation and file/process operations require individual maintainer inspection.
This is a conservative lexical screen, not a proof of safety. All existing
source-review checks remain in force.

The allowance is one unattended attempt per PR, three per author in seven
days, five per UTC day and forty per UTC calendar month across the project.
An attempt reserves its allowance before triage; rejection, interruption or
provider failure does not refund it. Stable GitHub account IDs identify authors.
A short admission job serializes the quota scan and reservation across PRs.
The scan includes open and closed PRs in immutable creation order; duplicate
or out-of-order results stop admission. A second, per-PR lock covers the
entire review and publication job for every event route. A queued round
reads the preceding round's findings after acquiring that lock.
The reservation consists of an original bot intent comment plus a matching
record from the dedicated App. Incomplete or ambiguous records stop new
spending until reconciled. Time passing never proves that a request had no
effect, and uncertain triage requests are not retried automatically.

Triage makes one request to the pinned Astra model, with no tools, at most
32,000 bytes of supplied PR material and 1,500 output tokens. Oversized input is
refused rather than truncated, before scanning the reservation history. Other
PRs' titles and descriptions are not included in this allowance or the prompt.
Triage can flag a duplicate only when this PR's own material establishes it. It returns a category and `pass`, `reject` or
`needs_maintainer`. A valid `pass` or `needs_maintainer` proceeds to the existing
two-reviewer round; valid uncertainty requires a collaborator's merge decision.
A malformed, missing or unconfirmed result stops before full review. Triage
cannot accept mathematics or override a finding. Outside editorial changes
also receive both full reviewers. Later rounds require `/protocol-b review`.

After both reviews accept and all merge checks pass, an authenticated triage
`pass` can support automatic merging in only two cases:

- Modifications to `docs/building.md` only.
- Newly added note/data files under `research/contributions/`, with suffix
  `.md`, `.tex`, `.json`, `.csv`, `.tsv` or `.txt`.

Deletions, renames and changes to existing research files do not qualify.
Review, acceptance and verification filenames are excluded case-insensitively.
The code rechecks the complete file list and Git entry modes before merging;
a model's category cannot widen these sets. `README.md`, credits, release and
policy documents, other documentation and all Lean contributions need an
unedited `/protocol-b merge <full head SHA>` comment from a current write
collaborator. The command uses existing current-head App acceptance without a
model call, and keeps the same required-check, up-to-date and ruleset checks.
It rereads current discussion and App-backed obligations before merging.
A newer objection or interrupted review blocks the old acceptance; the
merge command itself is authorization, not a disposition of a finding.
Existing admin scope overrides remain usable only when current admin
authorization and the discussion covered by that acceptance are unchanged.
Lean helper merges remain manual until a compatible independent type-theory
checker is established. A reviewer scope item still blocks unless an admin
explicitly overrides it. No release authority is granted by this process.

Research checks or Headline workflow completion and the hourly maintenance event can
reconsider an unstarted outside PR after its computations pass. Each wake reads
at most ten pages of the open-PR list and examines a rotating window of eight
PRs. The offset advances by eight per UTC hour, so a refused old PR cannot
continually displace younger PRs. A full tenth page requires maintainer
attention; an incomplete list is not used. All reads, including pagination,
share a 120-call budget per wake. Admission shares a separate 240-call budget
between the repository and App readers. These count API reads. A GitHub read that fails here is not sent again;
only finalization sends a failed read again, as [Failed reads at finalization](#failed-reads-at-finalization) says.
Budget exhaustion stops admission.

When no outside PR is due, the same wake can choose one collaborator's pull
request in the Lean lane for a
[carry-over](#carry-over-after-a-merge-of-the-default-branch). That choice has
its own budget of 120 reads and writes nothing.

The App records admission start and every refusal against the exact head.
Refused heads are skipped. Failed or pending computations become eligible for
reconsideration after 15 minutes; author/project quota refusals after 24 hours.
These are new mechanical checks, not replays of an admitted attempt. Permanent
refusals and uncertain effects require a collaborator. An active explicit
review command pauses unattended admission across the repository. Jobs that
prepare evidence or call reviewers do not start after the run is cancelled.

Only protected default-branch code runs; no triggering workflow artifact is
executed. The hourly pass also recovers pending admission jobs replaced by
GitHub's concurrency queue. Already reserved attempts are not replayed.
GitHub's held first-time-contributor CI runs still need a maintainer to approve
them; this change does not alter that repository setting.

Main can advance between admission and acceptance. The same-base and up-to-date
checks can then prevent merging, and a new head does not receive a second
unattended attempt. A collaborator must integrate and request review again.

For an uncertain intent, a maintainer reads the original run/attempt, original
bot comment, matching App checks and retained artifact before taking action.
Do not edit or delete the intent, refund its quota, or infer that a timed-out
request had no effect. Confirm any surviving run is terminal. If its matching
App record is missing or malformed, the lane stays closed until a separately
reviewed repair preserves the original identity and counts that slot. There
is no automatic reset or reconciliation command in this release. A collaborator
can explicitly request another review without erasing the earlier evidence.

Admission records retain the stage, reason, quota and original triage usage.
The final App record and run artifact retain full-review usage. Reported token
counters can overlap; they are not an invoice or an all-in cost total. The
run artifact preserves complete mechanical diagnostics when the App summary
shows only the reason. No second controller or local work journal is involved.

Each finalized round also posts a readable summary before its compact JSON
metadata. It shows both reviewer decisions, blocking findings, qualified
source-access limitations and overrides, and the next step. Long lists show
the first ten entries and explicitly link to the complete App check and
original reports. The summary never replaces those records or rewrites a
reviewer decision. Failure to post this explanatory comment is recorded in
the run artifact and does not invalidate the App result or prevent a protected
merge. The gate excludes its own summaries from new review history.

Working notes update one comment per reviewer/run. If they exceed the comment
limit, the comment shows recent notes and links to the run artifact containing
the complete notes. The review continues. After an interrupted run, retrieve
any omitted observations from that artifact; an unavailable artifact leaves
that part of the history unchecked. Completed reports are appended, and their
findings are supplied to later reviews. HTTP failures are logged. Except for the
missing-file case above, they remain infrastructure failures rather than
invented mathematical objections. Initial 429
and 5xx responses from a model provider get at most two retries. Rate-limit
retries wait at least 65 then 130 seconds, and respect a longer `Retry-After`
up to five minutes. A longer requested wait stops the run rather than retrying
early. Short backoff remains for other transient server failures. A recognized
Anthropic spending-cap error is not retried. Partly received
streams and uncertain GitHub writes are never automatically replayed.

A new default-branch commit does not invalidate an in-flight review if the
trusted workflow and instructions are unchanged. GitHub must still require the
PR branch to be up to date before merging. A new PR head needs a fresh run;
reviewers reuse unchanged mathematical arguments within their review scope.

### Documented limits

Earlier findings are read from `github-actions[bot]` comments. A collaborator
with write access can run a workflow as that bot and edit or delete its
comments. The gate therefore trusts collaborators to preserve review history;
it does not reconstruct tamper-resistant history from App checks across all PR
commits. Outside fork contributors do not have that ability. This limit does
not grant override authority. The dedicated App's records determine the
findings; authorization requires a current admin's new, unedited comment.
The gate checks GitHub's edit metadata and the exact current body, so changing
someone else's admin-authored comment cannot create an admin decision. Preserve substantive objections in the
project's findings record as well as the PR discussion.

Both reviewers receive a preflight context budget of 900,000 estimated tokens
when the complete GitHub diff changes a path under `manuscripts/`, `research/`
or `data/`, or `docs/current-manuscript.json`. Both sides of renames and deleted
paths count. Research paths are selected conservatively because they hold the
manuscript's tables, certificates and verifiers. Since 28 November 2026 the
same 900,000 applies when the diff changes the gate program, another
workflow, the gate's tests or the reviewer instructions: anything under
`.github/workflows/` or `tests/protocol_b/`, or
`.github/protocol-b-reviewer.md`. Other paths under `.github/` are not
selected. A review of such a change has to read the whole gate program,
and reviews of the three gate changes of 27 and 28 November repeatedly ended
at the smaller limit with an incomplete-scope item and no finding. Other PRs
receive 400,000. The budget is a ceiling on one request, not a target and
not a billing cap. For a gate change that ceiling is now 2.25 times what it
was. Each request sends the accumulated conversation again, so what a round
can cost also grows with the number of requests, and this guide gives no
bound in money. The budget cannot usefully go higher, because the reviewers'
published context windows are 1,050,000 and 1,000,000 tokens. A manuscript
version therefore gains no context budget from this change; its finite claims
are better covered by checks that run in CI and that reviewers cite. A review
stops without a verdict after 100 model requests (50 before that date), in
every profile. The reviewing job's 120-minute limit is unchanged and is shared
by both reviewers, so it can end a long review before the hundredth request;
that also leaves the pull request without acceptance.
This selection is automatic; the former `PROTOCOL_B_MANUSCRIPT_PROFILE` variable
is no longer read. It changes no authorization to start a paid review, spending
guard, or acceptance rule. The expanded profile fits the published
windows of [Astra 6](https://developers.openai.com/api/docs/models/gpt-6-astra)
(1,050,000) and [Fable 5.2](https://platform.claude.com/docs/en/models/fable-5-2/overview)
(1,000,000), checked November 14, 2026. Both budgets are totals,
including a 64,000-token output allowance and an 8,192-token formatting reserve.
The estimate includes instructions, tools and the full conversation. Ordinary
text uses UTF-8 bytes as a conservative token estimate. Successful Anthropic
web-result payloads instead use bounded accounting estimates: at most 20,000
for the standard profile or 50,000 for either expanded profile
for fetched text, 16,000 for a search result block, and 128,000 for a binary
fetch result. These estimates do not change the actual conversation sent to
the provider. Unknown block types and repository text receive no discount.

`read_pdf` reads the actual committed PDF through GitHub's file/blob API and
extracts 1-10 physical pages at a time. The result includes the commit, SHA256
and page numbers, so the raw URL's `application/octet-stream` type does not
prevent reading it. Ubuntu Poppler runs in a separate Bubblewrap namespace
without network or host home access and with no inherited credentials. Only
system libraries, the single input PDF and one writable output file are mounted;
memory, CPU, output size and wall time are bounded. Installation comes from
Ubuntu repositories, never from a candidate file. The privileged timeout kills
the isolated process group after 35 seconds; the caller does not try to kill
root-owned sudo. Tool versions are logged. Installation failure leaves the PDF
reader unavailable and does not prevent unrelated reviews. Isolation or extraction
failure returns a tool error, not a successful read, with no unisolated retry.
Scanned pages, images and layout are not verified by text extraction. Relevant
unread visual content remains an incomplete-scope item. Successful page reads
use the existing context allowance and whole-file reuse binding.

A reviewer may count a passing finite CI check as coverage of a printed table
after inspecting its complete workflow, checker and necessary dependencies,
and verifying that the executed check relates the actual printed table to the
committed data. `read_ci_job` obtains the actual job, attempt, successful steps
and execution commit. It accepts only direct `push` or `workflow_dispatch`
executions of the exact reviewed head in this repository, on the run's latest
attempt. Test-merge and fork runs are refused because their API head does not
establish the executed tree. A branch without an eligible direct run has no CI
table-coverage evidence through these tools. For workflow dispatch, the reviewer
must verify the actual inputs and any resulting skip or narrowing; unverifiable
inputs cannot support the claimed coverage. `record_table_coverage` requires complete admitted
checker/workflow reads and at least one admitted read of the table source or PDF,
a successful step and equal blob identities for the workflow, checkers, data
and table at the reviewed and executed commits. The reviewer records the exact
claim and limits, including checkout selection, generated inputs, caches and
ignored failures. Mechanical identity checks do not establish that the command
actually tests the table or that the checker proves what is needed; those remain
the reviewer's responsibility. The reviewer report and run artifact retain this
scoped CI reliance. The App stores a bounded summary with job/attempt/event/step,
blob identities and claim digests; the full records remain in the original run
artifact and reviewer report. The reviewer must actually inspect the relevant
table passages; one admitted read does not mechanically prove full table coverage.
This reliance cannot turn an error, missing argument or other incomplete
review into acceptance. Such a review is not reused across a changed head without
fresh CI inspection. Same-head retention still preserves its original evidence.

Before the first request, if its estimate would exhaust the output and recovery
reserves, the gate defers inline patches from that unsent packet. Every changed
file, all other file metadata and available hunk ranges remain. Reviewers must
fetch the affected sources and necessary context; deferral does not reduce the
review scope. Metadata that still exceeds the budget fails the existing hard
guard. No earlier conversation or source read is removed. The durable report's
`initial_packet` field records whether patches were deferred, their count and
the total changed-file count, even if the optional reuse binding is omitted.
The run artifact `<family>-initial-packet.json` also lists the deferred paths
and before/after estimates. Historical reports without this field do not make
a deferral assertion.

Old-side hunk ranges use GitHub's PR merge base; `read_file(base)` instead serves
the pinned current base tip. New-side ranges use head. The packet supplies the
verified `merge_base` SHA when patches are deferred, also retained in the durable
marker. The read tool still accepts only head/base revisions. The SHA identifies
the old revision but does not provide a supported retrieval route for both
reviewers. On a diverged base, old-side text may be unverifiable: the reviewer
must verify it independently or report the limitation and request an updated
branch before acceptance, not assume the old range
matches the current base. Deferred hunk ranges are navigation hints, not source
text or evidence that the removed passage was read.

After a response, the next estimate adds the larger of the new accounting
growth or the reported output-token count to the request's input-token count.
For Astra, the input count comes from reported usage. For Fable, it comes from
the streaming `message_start` input count, including cache reads and writes,
preserved before subsequent updates. End-of-request Anthropic usage can count
the same cached input repeatedly during internal server-tool calls; that
cumulative total is retained for diagnostics, not used as resident context.
If the initial count is missing after server-tool use, the previous preflight
estimate is used instead. The next usable request-start measurement
recalibrates the estimate. Before usable measurements, the full request is
estimated with the same byte and web-payload accounting rules.

Fable's requests cap web search at three uses and web fetch at five uses, with
`max_content_tokens` set to 20,000 for fetched text. Expanded manuscript reviews get
ten searches, twenty fetches, and 50,000 tokens per text fetch. `budget-profile.json`
records the configured variable, changed-path classification and selected limits.
This opt-in does not raise either provider account's spending limit. Direct calls share the
limit across a turn, including client-tool-result and `pause_turn`
continuations; programmatic calls through dynamic filtering reset per
request. Failed or pending direct calls consume the displayed allowance
conservatively. These are not review-wide quotas. Astra has no corresponding
local web-use cap. The fetch text limit is approximate and may truncate the
source; omitted text has not been reviewed. It does not cover binary PDFs.

The search and binary accounting reserves are assumptions, not provider
content limits or proven upper bounds. The guard enforces the selected 400,000- or 900,000-token
**estimate**, not a guaranteed ceiling on actual context or spending. A large
binary result can exceed the estimate within a request; the following
request-start measurement corrects it. Provider-side web tools can add
context during a request. The token-counting
endpoint does not support the gate's server tools, so the gate does not send an
incompatible counting request or silently remove those tools. An independent
tool-result guard permits 1,200,000 characters in the standard profile and
2,700,000 in the expanded profile, proportional to the context budget. Before a file, file-list or
history result is returned, the gate measures the complete projected next
request, reserving small error results for other calls in the same batch and
4,096 tokens for recovery. It also reserves another 64,000 tokens for the
reviewer's own output to enter the next request. An oversized read returns a tool error and leaves
the review running. Every result includes `remaining_context_tokens` and
`remaining_tool_characters`, which are planning estimates rather than exact
token allowances. Every client tool result, including an error, also includes
`web_uses_remaining`: Fable's remaining direct uses, the next request's
programmatic maximum, and the fetched-text truncation warning. Provider-owned
server-result blocks are replayed unchanged. Rejected repository results
neither count as source reads nor complete the history
requirement. The model can retry a smaller read. The pre-request check remains
the final safeguard for unexpected growth, such as a large server-tool result.
When the remaining allowance falls below the reviewer-output reserve, trusted
instructions tell the reviewer to finish now and list everything not reviewed.
The original system prompt, tools and earlier messages remain unchanged to
preserve signed thinking. Runtime guidance is appended after a user/tool-result
message; a Fable `pause_turn` is resumed unchanged before that guidance can be
inserted. See the provider's [append-only instruction rules](https://platform.claude.com/docs/en/build-with-claude/preserved-thinking/change-tools-or-instructions).
A finish-now report records whether source/history reads were admitted. Without
history, every earlier finding stays unresolved in code. Without either read
prerequisite, the gate records an explicit incomplete-review scope item. An
admin may override it with the missing coverage still recorded as incomplete. These completed rejection reports
can still be reused to avoid another automatic charge on the same head.
Required computation failures are checked before each model turn and again
after every provider retry backoff, before a further paid request is sent.

An immediate cross-reviewer stop on a fatal finding is a separate follow-up;
this change does not add a fatal-finding field, shared cancellation flag or a
ban on later automatic rounds specifically because a finding is fatal.
An incomplete necessary check belongs in the unreviewed-scope list with a
request for changes. It creates an administrative scope item rather than a
mathematical-error finding. Without an explicit admin override, incomplete
coverage remains blocking. The gate never silently truncates conversation
history or repository reads and never labels a partial review complete. This does not make
provider-truncated web content a complete source read.
Scope reads to the changed argument and affected consumers.
Split a review that cannot fit while preserving all necessary dependencies.

Anthropic caching uses a one-hour TTL. This reduces expiration during long
turns, but cannot guarantee cache hits. One-hour cache writes cost 2x base input
price, compared with 1.25x for five-minute writes; cache hits are cheaper. Cache
reads do not count toward the default input-token rate limit, while new input
and cache writes do. Other simultaneous requests can still exhaust the shared
rate limit. These changes do not raise an account spending cap.

Sources: [prompt caching](https://platform.claude.com/docs/en/build-with-claude/prompt-caching),
[rate and spending limits](https://platform.claude.com/docs/en/api/rate-limits),
[token-counting limitations](https://platform.claude.com/docs/en/build-with-claude/token-counting),
[web fetch caps and content limits](https://platform.claude.com/docs/en/agents-and-tools/tool-use/web-fetch-tool),
[cumulative server-tool cache usage](https://platform.claude.com/docs/en/build-with-claude/context-editing#server-side-tools).

## Collaborator commands

A current collaborator with write, maintain or admin access can request a run:

```text
/protocol-b review
```

The check summary prints full finding and scope-item IDs. Only a current
repository admin may decide a deadlock:

```text
/protocol-b override FULL_HEAD_SHA RUN-ATTEMPT-REVIEWER-FINDING_ID Reason for this decision
```

Use each finding or scope item's full displayed ID. One command may name several
IDs separated by commas without spaces, with one reason applying to them all. A run
checks current admin access and the exact head. It takes the preserved review
records from this App's check output, never from a bot comment claiming acceptance.
If every blocking finding other than a qualified source-access limitation,
and every incomplete-scope item, is covered, it passes
without another model call. A stale head, wrong model or uncovered item still
blocks. The summary records the admin and reason and states that affected
claims are **not outside reviewed**. An incomplete review stays recorded as
incomplete after the override.

A repository admin supplies build evidence for the Lean project with a third
command, `/protocol-b lean-evidence`, followed by one record. It starts no run and calls no model. See
[Owner-attested Lean evidence](#owner-attested-lean-evidence).

## Testing before activation

1. Obtain non-author-family review of the implementation and its repairs.
   Commit the inactive workflow to the default branch only after that review.
2. Configure the App and default-branch-only Environment above. Keep
   `PROTOCOL_B_MODE` unset or `off` until the designated test PR is ready.
3. Set repository variables `PROTOCOL_B_MODE=test` and `PROTOCOL_B_TEST_PR` to
   the throwaway PR number. No other PR receives a test review. Test mode never
   requests auto-merge; its check is named `Protocol B / test review`.
4. Exercise a fork PR. Confirm both exact model IDs, file and web source reads,
   both tool-stream formats, and an App-issued check on the correct head. Test a
   no-argument `read_history` call and a resumed Anthropic `pause_turn`.
5. Introduce an intentional error, observe rejection, repair it, and confirm
   both reviewers address the finding. Test a head change, interruption,
   unauthorized override and authorized override. Confirm an unrelated Actions
   check or forged bot comment cannot substitute for the App's decisions.
6. Verify that a branch or tag workflow cannot obtain the Environment keys.
   Record run links and limitations. Do not describe offline simulated reviews
   as live model validation.
7. After the owner approves activation, preserve all 13 computation checks and
   strict up-to-date protection, require `Protocol B / review` **from the new
   App's integration ID**, enable repository auto-merge, and set
   `PROTOCOL_B_MODE=live`. The ruleset's bypass list must be empty. The owner
   must confirm this and record the ruleset ID, target, active state and date
   in the settings readback before deploying the direct-merge path.
   Verify an authorized throwaway change completes the
   protected merge path. Update the deployment wording to reflect the result.

The workflow checks the required contexts, App pin, strict up-to-date flag
and repository auto-merge setting before either merge path. It cannot
configure them itself. Enforcement of the other rules on the merge request
depends on the deployment condition that the ruleset's bypass list is empty;
the workflow's branch-rules query does not verify that list.

On November 14, 2026, owner Elliot Glazer reported that ruleset `26781429`,
"Main branch PR and CI requirements", is Active, targets `main`, and has an
empty bypass list. He reported that Fable saw the screenshot. This is recorded
as an [owner readback](reviews/activation-2026-11-13/settings-readback.md#owner-readback-november-14-2026),
not as a fresh API verification by this workflow. The condition must remain
true for the direct-merge deployment; a later settings change requires a new
readback before relying on it.

After App acceptance, it reads all required check contexts from the effective
rules, across every page, and their results on the reviewed head. The immediate path requires
completed successful check runs from the required App identities. A legacy
status cannot stand in for an App-pinned check; any same-name legacy status
must also be successful. A check run with no App identity does not match.
Missing, pending, failed, neutral or skipped check
runs do not qualify for the immediate path. The gate's own non-required Actions
job can still be running without preventing that path.

When every required result qualifies, the workflow requests a direct merge
through GitHub's protected merge endpoint, with the exact reviewed head SHA.
It rechecks the head, destination branch and trusted policy before requesting
the merge. It also compares the latest observed default-branch tip to the
reviewed head and requires an integer `behind_by` of zero before the direct
merge request. A missing, invalid or nonzero value, or a failed comparison,
blocks the direct merge. This checks containment independently of GitHub's
strict setting. The comparison uses fixed commit SHAs. A default-branch
advance after the comparison is still subject to GitHub's strict rule under
the empty-bypass-list deployment condition. The merge request's SHA parameter
protects against a changed PR head. When required checks are not all successful,
the workflow requests auto-merge, leaving GitHub to
wait for its merge requirements. An API refusal remains a reported failure;
there is no automatic replay of an uncertain write. Readiness, the compared
commit SHAs and `behind_by`, and merge responses are retained in the run artifact.

If GitHub returns the known `UNPROCESSABLE` refusal that the pull request is
already in clean or unstable status, the gate performs one new
readiness check, including the current rules, required checks, head and policy.
If those checks now pass, it attempts the same guarded direct merge. Otherwise
it reports the refusal. It does not repeat the auto-merge mutation. A transport
failure, HTTP rejection, unknown GraphQL error, or ambiguous partial success is
not treated as that refusal and does not initiate another merge attempt. A null
mutation result alone is not evidence that the write had no side effects.

Merging with the workflow's `GITHUB_TOKEN` does **not** trigger `main`'s `push`
workflows. After a **direct merge**, this gate reads the PR back and confirms from
that one answer that it is merged with the reviewed head into `main`. It does not
poll until the PR reads as merged. The confirmed commit must
match the PUT response and be contained in `main`. Only then does it dispatch
Research checks and Headline, each with `ref: main` and no
inputs. This needs Actions write permission on the workflow token. It does not
change the receiving workflows or the check-only App's
permissions, and it sends no environment secrets to the dispatched jobs.

The dispatch uses GitHub API version `2026-03-10`, which returns the new run ID.
The gate reads that exact run and records its `head_sha` alongside the confirmed
merge commit. GitHub can answer 404 for a new run for some seconds. On
23 December 2026 (UTC) that failed the job after the merges of pull requests 217, 221
and 224, although both workflows had started each time. The gate now reads the
same run again while the answer is 404, after waits of 2, 4, 8, 16 and 30
seconds, so it waits for six answers at most. It never sends a dispatch a
second time. When finalization made the merge, a read of the run that fails
is first sent again as
[Failed reads at finalization](#failed-reads-at-finalization)
says. A merge that the `/protocol-b merge` command makes is made in the review
step, where no failed read is sent again. Any answer that then remains other
than the run or a 404, and a 404 as the sixth answer, is recorded in that
workflow's receipt as before, and the job fails after the other workflow was
attempted.
`main` may advance between merging and dispatching. In that case
the artifact records the difference; it does not pin, rewind, or claim to have
tested the older commit. Both receiving workflows retain their existing
concurrency and cancellation behavior. The Headline job checks the Lean
sources and statements against recorded hashes and compiles no Lean.

A dispatched run is not identical to a push-triggered run. The manuscript version
check validates current state; its publication-transition check has already run
on the PR.

**Deferred auto-merges require a manual step.** The review job does not poll for
them, and there is no closed-PR or `workflow_run` handler. Once a maintainer
confirms a deferred merge, they must open Actions and run both **Research checks**
and **Headline** with branch **main**. The same applies if
auto-merge was already enabled. `post-merge-manual.json` records this limitation
in the gate artifact. A successful App check is not evidence of post-merge tests.

For direct merges, `merge-result.json`, `merge-confirmation.json`, and the two
`dispatch-*.json` receipts are retained with the review artifact. Each receipt
records intent before the API call, its response after acceptance, and the
actual run ID, URL and head SHA after verification. A failed or uncertain
dispatch is not retried automatically. The other workflow is still attempted.
Inspect Actions and these receipts before manually starting any missing run;
an accepted dispatch or returned run ID is not evidence that its checks passed.
A merge readback that fails, in finalization after the repeats of
[Failed reads at finalization](#failed-reads-at-finalization),
or that does not show the merge, also requires reconciliation before dispatch.
See GitHub's [workflow-trigger rules](https://docs.github.com/en/actions/how-tos/write-workflows/choose-when-workflows-run/trigger-a-workflow),
[dispatch API](https://docs.github.com/en/rest/actions/workflows#create-a-workflow-dispatch-event),
and [merge endpoint](https://docs.github.com/en/rest/pulls/pulls#merge-a-pull-request).

### Failed reads at finalization

The finalization step publishes reviews that have already been paid for. One
failed read there once lost the publication of a completed round. From the
start of that step, each of its two GitHub clients sends a failed read again,
at most twice, after 2 and then 5 seconds.

- A read is a GET without a body, or the one fixed GraphQL query that asks
  whether a comment was edited.
- It is sent again only after HTTP 500, 502, 503 or 504, or when the request
  ended in an operating-system error in place of an answer: a refused or reset
  connection, or a timeout while the request was sent or its answer was read.
  A failure to write an error's record on the runner counts as such an error.
  Every other answer is final.
- This repeat never sends a write. A POST, PATCH, PUT or DELETE, the merge,
  the auto-merge mutation and a workflow dispatch are outside it. One write
  can still be sent a second time in finalization, under an older rule of its
  own: a report comment whose posting failed during the review, as
  [Preserving findings when delivery fails](#preserving-findings-when-delivery-fails)
  says.
- The reads after a merge that finalization makes belong to this step too:
  the reading of the merged pull request and of each dispatched run. A merge
  that the `/protocol-b merge` command makes belongs to the review step, and
  its reads are not sent again.

Before finalization a GitHub request that fails is not sent again. That
covers routing, admission, preparation and the review itself. The two waits
of the preparation job read GitHub again every 30 seconds, until the runs
they wait for finish or a time limit passes. A request that fails there ends
the wait.

## Live-test scope and deferred cases

The owner selected PR69 for the initial live tests: a correct lemma, a deliberate
error, an authorized override of every finding, and repair of the lemma. Each
test must be reported from its actual App check and reviewer records. A same-name
check is excluded at activation by reading back the ruleset's App integration ID.

Observed on November 13, 2026, America/Los_Angeles (PST). The later rows are
November 14 in UTC. Exact UTC times, heads and preserved App outputs are in the
[live-test evidence](reviews/activation-2026-11-13/README.md#live-test-evidence).

| Case and run ID | App evidence | Published reviewer evidence and result |
|---|---|---|
| Correct lemma, `43527659588` | [132237414556](https://github.com/elliotglazer/diophantine-z-q/runs/132237414556) | [Astra](https://github.com/elliotglazer/diophantine-z-q/pull/69#issuecomment-6867595525) and [Fable](https://github.com/elliotglazer/diophantine-z-q/pull/69#issuecomment-6867587047) accepted; App success. |
| Deliberate false lemma, `43540895723` | [132281047204](https://github.com/elliotglazer/diophantine-z-q/runs/132281047204) | [Astra](https://github.com/elliotglazer/diophantine-z-q/pull/69#issuecomment-6869397404) and [Fable](https://github.com/elliotglazer/diophantine-z-q/pull/69#issuecomment-6869390780) requested changes; App failure with four full finding IDs. |
| Authorized overrides, final run `43541825778` | [132283952957](https://github.com/elliotglazer/diophantine-z-q/runs/132283952957) | No new reviewer verdict: the App used the completed rejection reports above, named `elliotglazer`, and marked the affected claims **not outside reviewed**. All four findings were covered. |
| Repaired lemma, `43542130192` | [132284917858](https://github.com/elliotglazer/diophantine-z-q/runs/132284917858) | [Astra](https://github.com/elliotglazer/diophantine-z-q/pull/69#issuecomment-6869581747) and [Fable](https://github.com/elliotglazer/diophantine-z-q/pull/69#issuecomment-6869577863) accepted and each marked all four findings resolved; App success without an override. |

The four override review steps lasted 6, 5, 5 and 9 seconds. Their App outputs
show the first three blocked for incomplete coverage and the last successful.
The [preserved timing records and historical override branch](reviews/activation-2026-11-13/README.md#override-execution-evidence)
support the operator's zero-model-calls observation: that branch reads existing
App decisions and does not invoke either model. The downloaded artifacts also
contain no model-turn records. Short duration alone would not prove zero calls;
this is execution-path evidence, not independent provider billing telemetry.

The owner deferred live tests of an interrupted run, an unauthorized override,
and a real Anthropic `pause_turn`. A branch/tag workflow attempting to obtain
the Environment keys has also not been tested. The App pin was read back, but
a deliberate forged-check merge attempt was not run. At this snapshot, a
successful protected live merge and its post-merge workflow trigger have not
yet been observed: PR87 is the activation test and PR88 used owner bypass.
The broader checklist remains a list of obligations and coverage to pursue,
not a claim that these omitted tests passed. The owner activated with these
recorded limitations; the pre-activation review requirement was not deleted.

GitHub has announced a default restriction on public `pull_request_target`
workflows from December 2, 2026. The repository's future Actions-policy setting
has not been verified here. If automatic triggers are restricted, collaborators
can request `/protocol-b review` or use the default-branch manual dispatch;
an absent App acceptance still blocks the protected merge.

## Reproducing offline checks

From the repository root, with Python's standard library:

```sh
python -B -m unittest discover -s tests/protocol_b -v
```

These tests load the actual inline program from the workflow. All model and
GitHub responses are simulated. They require no keys and publish nothing.

For a necessary paywalled source, first reuse an eligible unchanged application
review or find a lawful public primary-source copy. If the changed application
still cannot be checked, identify the exact passage for a collaborator. Do not
buy access or transmit restricted copies automatically; obtain any needed
authorization separately. That application remains unchecked until addressed.


## Review continuity and source-access limitations

Elliot authorized these rules on November 14, 2026. This change does not alter
the designated App, keys, ruleset, approved models, merge permissions or override
permissions.

An acceptance is retained for the exact head even if the other reviewer needs
another round. The accepting model is not called again. The evidence must be a
completed review by the exact approved model in the designated App's own check,
bound to this PR. Bot comments only locate those checks. A later transport failure
does not erase an earlier acceptance. Reuse requires the same trusted workflow and reviewer instructions as the
original review. Changed gate policy invalidates retained reviews; there is no
author-maintained compatibility file. Previously undispositioned findings still block. The latest completed verdict from each reviewer supersedes its earlier verdicts across heads. If it cannot be reused, that reviewer must run again; an older acceptance cannot be revived. An incomplete or failed attempt does not erase a completed verdict.

New reports attempt to store an optional rebase binding for the complete diff,
the source passages actually returned at head or base, both sides of diff hunks
whose text was displayed in the initial packet, and file-discovery results.
Deferred patches and their hunk ranges do not count as displayed or read text;
subsequent admitted source reads still count. The complete original diff remains
the change identity. Diff old-side passages use the pinned merge-base commit;
an explicit `read_file(base)` still uses the pinned current base tip. Hunk text
and counts of displayed hunks must match those source revisions before a binding
is made or reused. A binding can also be omitted for output capacity; the durable
`initial_packet` marker remains in the report independently of that binding.
A deferred review whose merge base differs from its reviewed base tip gets no
rebase binding: necessary merge-base reads through web tools are not tracked.
The reuse consumer also rejects such a report across heads, even if it contains
a binding. Same-head retention remains available under the existing rules.
If the merge base or displayed passage identity cannot be established, rebase
reuse is disabled. Older bindings without this distinction cannot authorize a
new head. After a rebase, each exact passage must occur uniquely
in both its original and its new file; movement of line numbers is allowed, edits inside the passage
or an ambiguous duplicate require fresh review. Repository PDFs requested
through read_file and mandatory policy inputs, including the workflow, retain
whole-file identities. An unavailable or truncated diff cannot authorize reuse.
This permits disjoint edits in one manuscript while preserving the dependencies
the reviewer actually examined. It does not establish that an unread passage is
irrelevant; finding the relevant dependencies remains part of the source review.
Older reports without the current binding can be reused at their original head,
but not after a rebase.
A complete negative verdict may carry across an unchanged rebase without
repeating its cost; `/protocol-b review` asks the non-accepting reviewer to try
again. Original head/run/attempt remain intact and `reused_for` records the new
head. `review-reuse.json` records the source App check IDs. Current CI, head and
protected-merge checks still run normally.
An override remains bound to its original head and current authorization; a
conditional acceptance does not carry that override across a rebase. Reuse-only
runs do not consume or exceed the four-paid-automatic-round limit. The override
consumer accepts an App-authenticated effective head after rechecking the rebase
binding, but still requires authorization for every finding on the current head
except qualified source-access limitations.

Each new report records a fixed-size digest of the complete discussion and
interrupted-observation snapshot admitted to that review. The snapshot itself
is preserved in the run artifact. A newly observed comment cannot disappear when separate acceptances
are combined. If a reviewer already needs to run, it receives that history. If
both proof reviews are retained, one reviewer assesses a supplement about the
unexamined observations instead of repeating the unchanged proof audit. A last
history read before acceptance detects observations arriving during the run.
Missing history coverage blocks model acceptance. An authorized override does
not require a further paid review merely because a comment was added. The four-paid-round limit also
applies to automatic supplements. A supplement retains the union of the original
proof review and supplemental source dependencies; missing original bindings
disable rebase reuse.

Original policy refs remain recorded. Both exact-head and rebase reuse retain
the existing same-policy requirement. A changed head must also pass the rebase
binding, including the workflow's whole-file identity.

Reviewers give structured source checks for every published passage opened for
a changed application, even before an access finding exists, and also record
unavailable passages. An
access-only finding is nonblocking only if every named source passage has a
matching `verified` check from the other approved reviewer. That check attests
both reading the exact passage and checking its application without objection.
The history tool exposes the earlier reports' structured source checks, so a
reviewer can use the exact peer passage ID in a later round. No keyword matching
guesses that an older untyped objection was access-only.
When the same source remains unavailable in a later round, the reviewer keeps
the original full finding ID in both `prior_findings` and `access_limitations`,
and keeps the exact source IDs. It does not create another new finding for
that same access failure. The original finding and the reviewer's actual
decision remain visible. Each named passage still needs the other reviewer's
verification; an unqualified older finding is not silently merged with a new
one. A distinct mathematical objection is assessed separately.
Missing arguments, mismatched hypotheses, missing review history, incomplete
review and context exhaustion remain blocking. The original verdict and finding
are retained; the check and artifact list the limitation and which reviewer
verified its sources. This is not a collaborator override or a claim of unanimous
source inspection. Both reviewers' findings must otherwise be resolved.

The same-head and rebase paths do not use candidate code, credentials or
candidate-supplied approval files. The offline continuity suite checks partial
acceptance reuse, approvals from separate rounds, wrong App/PR/model rejection,
changed diffs/dependencies, retained negative decisions, and matching versus
mismatched source-access evidence. The standard/expanded profile controls are
unchanged by this implementation.

Optional rebase bindings are omitted if they would overflow a permanent comment
or the combined App check payload. The completed verdict and every finding are
retained; the omitted binding remains diagnostic evidence in the run artifact,
but cannot authorize rebase reuse. No substantive finding is truncated.

A completed App check that validates reuse for a new head establishes that exact
effective head. Dropping its optional binding does not invalidate unchanged-head
retention or a current authorized override; any subsequent different head still
requires a valid binding or a fresh review. Original review provenance is kept.

Supplements retain source attestations with their original reviewer, head, run
and policy. A new check for the same source ID supersedes the retained one,
including an explicit withdrawal recorded as unavailable. Later unrelated
supplements cannot revive withdrawn verification. The combined decision and
history tool use this evidence without claiming a fresh inspection occurred.

Superseded attestations are removed from the inherited copy; surviving entries
retain compact original provenance. If this evidence still exceeds output
capacity, the full omitted data stays in the run artifact and cannot authorize
source-access relief. This also applies to current source checks when two valid
fresh reports exceed the combined App payload limit. Omitting current checks
also removes that report's inherited evidence, so a removed withdrawal cannot
expose an older verification. The decision is recomputed before publication. Completed
verdicts and findings remain, including a rejecting supplement; missing evidence
does not revive an older acceptance or a withdrawn source verification.


### Source-access relief when other findings need a decision

A source-access limitation qualified by the other reviewer's exact-passage
verification does not need a second, explicit override when a separate
substantive finding blocks the same round. The gate records that limitation
even while the other finding remains blocking. It requires an override only
for the remaining unresolved findings. Every active occurrence of an ID must
qualify for source-access relief: a substantive objection by either reviewer
cannot disappear because the other report calls the same ID access-only.
Original reviewer decisions and source evidence remain in the record.

When all unresolved findings are qualified access limitations, an override
command does not grant acceptance. It directs the operator to an ordinary
review, which checks discussion coverage, prior dispositions and computation
status. A malformed, stale-head or unknown-ID command cannot replace that review.
In a mixed case, an authenticated override of the remaining substantive findings
uses the existing human-decision path without another model call, including
when there is new discussion. Qualified limitations stay recorded if some other
finding still lacks an override; the overall check remains blocked.


## Blocking findings and nonblocking notes

Fresh findings carry a severity, `blocking` or `note`. Blocking findings identify
a substantive error, a specific unclosed gap, or a source-access limitation
under the existing peer-verification rule. A gap must locate the missing step
and record an attempt to close it, including the obstruction that remains.
Pure wording, naming, typography, style and optional exposition are notes.
A short implicit step reconstructed from the existing argument is an expository
note, with its derivation. A previously recorded substantive gap still follows
the audit-integration rule: its repair must be located in the current primary
proof source or cited result and incorporated at the consuming step. A new
load-bearing proof appearing only in a reviewer report does not close it.
The contributor need not fix those notes for this PR to pass.

Reports also state `scope_complete`. Unread work and an interrupted or exhausted
review cannot become an acceptance merely because no mathematical error has
been found. A completed review with only editorial notes meets the review
requirement, even if its original decision says `changes_requested`; that
original decision remains visible, and the gate does not call it unanimous
acceptance. Substantive findings and unresolved earlier findings still block.
Historical reports without severity retain their blocking meaning. Earlier
findings require an explicit disposition grounded in the current argument.

Set the repository variable `PROTOCOL_B_NOTES_ISSUE` to the number of an open
issue in this repository used for optional cleanup. After finalizing a round,
the gate appends its nonblocking notes there with their original finding IDs,
locations, PR head and App check. Reused notes are not posted again. The full
reports and a `nonblocking-notes.json` artifact also retain them. If backlog
delivery fails, the original PR report remains durable, the failure is recorded,
and it does not change review acceptance or stop a protected merge.



### Admin decisions on incomplete review

Only a current repository admin can override a finding, both when the command is
received and when stored override comments are read back. A non-admin override
has no effect and receives a short explanation, with the one exception below.
Write-access collaborators keep automatic reviews, `/protocol-b review`, and
ordinary protected merge access.

#### Scope decisions by a collaborator who is not the author

A collaborator with current write or maintain access may accept incomplete-scope
items with the same exact-head command when all of the following hold. Otherwise
no item is accepted and the item needs an admin. The gate screens a command
first: it must name the current head and only scope-shaped IDs, and the
commenter and the changed paths must qualify. A command that fails this screen
is ignored with a short reply and no check is created. A command that passes it
starts a check, which ends unsuccessful with a reply if an ID is not in the App
record, is not eligible, or discussion is uncovered.

- The pull request's author is a current collaborator. An outside author's
  accepted pull request waits for a separate `/protocol-b merge`, and a decision
  bound to the default branch's tip cannot wait, so those stay with an admin.
- The commenter did not open the pull request and is not the GitHub author or
  committer of any of its commits. The gate cannot tell who operates an agent,
  and a commit made under another account's name is not attributed to its
  pusher, so a collaborator should not decide a pull request that their own
  agent wrote.
- Every ID in the comment is a `scope-RUN-ATTEMPT-REVIEWER` item in the current
  App record. A comment that also names a finding is refused as a whole.
- The App's own record for this head holds a completed report from that
  reviewer which lists what it did not read. Eligibility is computed from the
  App record alone; a report comment never establishes it. A review that did
  not start or was interrupted (the gate writes its own "Review interrupted"
  entry for those), a report delivered without the required history read, a
  report whose metadata failed, an identity problem, a rejection that reports
  complete scope and no finding (so there is no list to accept), or a list too
  long for the App record stays an admin decision. The ordinary eligible case is
  a completed report that requests changes only because it lists unread work.
- No discussion on the pull request is left uncovered. If a comment, review
  comment or interrupted-review observation exists that no completed review has
  covered, the decision is not applied: accepting a reviewer's listed omissions
  is not authority to set aside an objection nobody examined. An admin's
  override is unchanged in this respect.
- Every changed path, both names of a rename included, lies under
  `research/contributions/` and is not a Lean source or a Lake configuration or
  toolchain file. The paths and the commit authors are read from a comparison
  of two exact commits, the default branch's current tip and the head, not from
  the pull request's file listing or its recorded base, which GitHub does not
  keep current. The head must contain the default branch's tip, so the compared
  change is exactly what merging would do; a branch that is behind needs
  updating first. The tip is read by its full branch ref and stored with the
  decision. The gate rechecks it before it records success, when it publishes
  the check, and before it requests a merge; if the default branch is no longer
  at that commit the decision no longer applies. For the same reason a
  collaborator's decision is accepted only when every other required check has
  already passed on the head, so the gate merges at once; it is never left to
  deferred auto-merge. If the merge attempt ends without a confirmed merge,
  whether it fails, is held for an outside author's merge approval, or would
  have to be deferred, the gate reads the pull request again. If GitHub does
  not report it merged at the reviewed head, the gate replaces the successful
  check with a failed one, so that a later merge, by hand or by auto-merge a
  person had enabled, needs a new decision. If it is merged at that head, the
  successful check stays as the record and the later failure is reported by
  the job. All four tip checks read the fully qualified branch ref. This
  withdrawal is a best effort, not a guarantee. The successful check is
  published before the merge is attempted, so it stands if the runner is lost
  in between or the withdrawing request fails; the round summary and the
  acceptance comment on the pull request are not rewritten; and a held merge
  ends the job successfully although the check is now failed. Also not
  excluded: a default-branch push in the instant between the last check and
  the merge call, which names only the head. A comparison with 300 or more files or
  250 or more commits, or whose file count differs from the pull request's,
  needs an admin. Everything else needs an admin: files the current-record
  checks execute, `research/versionNN/`, other research folders, Lean,
  manuscripts, releases, documentation, workflows, scripts and tests. Inside
  `research/contributions/` the outside lane's name-based rule for words such
  as "review" or "audit" is deliberately not applied: a note there does not
  change what the manuscript claims, and adopting it takes a manuscript
  version with its own review.
- An admin's decision on an item is never replaced by a collaborator's.
- The comment is new and unedited, and the commenter still has access when the
  stored comment is read back.

The App record names the collaborator and marks the decision
`scope-collaborator`. The check summary and the round summary posted on the
pull request each say, item by item, whether an admin or a collaborator who is
not the author accepted the incomplete scope. A collaborator's decision is
applied in override-command runs on that head (its own, and any later one, where
it is revalidated) and on the merge recheck. It is never passed to a review as
an authenticated override. If an admin later overrides a finding on a head that
has a stored collaborator decision, the admin's comment should name the scope
items too. Otherwise the stored collaborator decision is part of what is
applied, and the run fails closed if discussion is uncovered, the default
branch has moved, or another required check has not passed. A
scope item from an earlier round that a later review left unresolved is never
eligible for a collaborator. Findings stay
blocking until an admin decides them, so this never accepts a pull request on
which a reviewer raised an unresolved objection.

Incomplete review is always presented as an explicit administrative item with
ID `scope-RUN-ATTEMPT-REVIEWER`. This covers unfinished scope, missing required
source/history reads, rejection without an actionable finding, and a review
that did not start or complete. Its record includes the unreviewed work or says
that no itemized list was produced, with links to the original records. This is
not a finding that the mathematics is false. An admin may accept the item with
the ordinary exact-head override command and a reason. The resulting App record
and summary say the PR was accepted with incomplete reviewer scope; they do not
change an incomplete execution or rejecting model verdict into acceptance.
A long unreviewed-scope list stays in the original report and artifact; the App
record retains its hash, item count and location instead of overflowing the
check. The scope item remains incomplete and explicitly overridable.
Even if neither model review ran, an admin can accept the two recorded scope
items explicitly; the resulting record still says neither review ran.

Every remaining substantive finding also needs its own resolution or override.
An override must come from the App's records for the current head and policy.
Stale-head and wrong-model protections, required computations, and the protected
merge rules still apply. Runtime coverage records for missing reviews explicitly
say no model verdict was produced; they do not invent a model execution.

For gap findings, the attempted-resolution text-length minimum merely rejects
empty or near-empty fields. It does not certify the quality of the attempt.
The reviewer must actually attempt the derivation or check the relevant source.
Backlog notes are grouped into bounded comments per round, with individual note
markers retained so reused notes are not duplicated.

### Unedited admin commands

One command can name several full finding or scope IDs, separated by commas
without spaces, followed by one reason applying to all of them:

```text
/protocol-b override <full-head-SHA> <full-ID-1>,<full-ID-2> <reason>
```

The single-ID form remains valid. Each listed item retains its own record,
pointing to the same admin comment and reason. Use only the current head's
full displayed IDs. An unrecognised ID rejects the whole comment; the reply names
the comment and those IDs so the admin can post a correction. The summary lists the
items actually applied from the authenticated App record. The command makes
no model call.

Scope IDs are recognized from the authenticated App record when processing an
override command or rechecking a merge. The ordinary review-history path does
not yet seed that scope set. A later review on the same head therefore ignores
a stored multi-item command containing a scope ID, including its other items.
This fails closed; the admin must post a fresh command against the resulting
App record. A scope-shaped ID in a report comment alone is never sufficient.

Only repository admins may override reviewer findings. The gate checks current
admin permission when receiving a command and again when reading stored override
comments. The scope decisions described above are the only non-admin use of the
command. Edited comments are not accepted, including edits made by an admin;
post a new comment instead. Both timestamps and GitHub's `lastEditedAt`/`editor`
metadata must establish an unedited comment with the matching body and author.
Missing metadata fails closed. Apart from the scope decisions above, a non-admin
collaborator's override has no effect and receives a short reply. The gate's ignored-override replies do not alter the
reviewed discussion digest or trigger paid supplements. Write-access collaborators retain automatic review, `/protocol-b review`,
and ordinary protected merge access. The admin-only rule for findings does not alter any review,
computation, head-binding or merge requirement.


### Preserving findings when delivery fails

Repeated final submissions with exactly the same finding content share one
item, even if a correction shortens an overlong ID. The runtime preserves the
original submissions and records the ID aliases. Different objections or
locations are not combined by a similarity guess. Filling in the attempted
argument for the same objection does not create another finding; all original
attempts remain in the delivery record. Reusing an ID for a different objection
creates a separate item, and the earlier objection still needs a disposition.

An originating reviewer's validated resolution closes its own finding even
when the other review did not complete. Automatic carry-forward copies do not
require a second resolution. The original reports remain unchanged, and the
App summary names the reviewer who resolved the item. An actual objection from
the other reviewer remains blocking, as does a later reopening. An incomplete
review still has its separate scope item and requires completed coverage or an
explicit admin override; closing a finding does not imply a completed review.
The runtime marks the positions of automatic copies in the App-authenticated
envelope, outside the model's report. Matching text alone cannot classify an
objection as an automatic copy, and completed reviews never use those markers.

An absent or incomplete review carries unresolved obligations from the PR's
App-authenticated earlier records across heads. An empty later record cannot
erase a prior objection. These carried obligations are runtime metadata, separate
from the original model verdict, and each still requires resolution or an
exact-head admin override in addition to any scope item.

Each finding or disposition is applied at its first App-recorded occurrence,
bound to its original run, attempt, reviewer and head. Reusing or copying that
report into a later check does not make an old resolution new. A later reopening
therefore stays outstanding, including across a return to an earlier head and
when its report comment was not delivered. Retained acceptances need a supplement
for these outstanding objections even if they previously resolved the same ID.
Only a new completed disposition or an explicit admin decision covers them.

An origin closure applies only on the head recorded with that resolution.
It can relieve an automatic retained copy, but never hides a selected envelope's
own fresh finding or genuine unresolved disposition, even at that same head.
The override accounting and displayed summary use the same rule. Returning to
an older commit does not import a resolution established only on a newer commit.

An explicit finding ID in a selected report covers only that report's actual
occurrence. Other unresolved occurrences retain their reviewer and observation
identity, including when several reviewers disagree under one ID. A source-access
limitation cannot excuse one of these retained substantive objections. A new
review must resolve it, or an admin must explicitly decide that finding.

Automatic reopen, ready-for-review and repeated synchronization events recheck
the cached review against later obligations and discussion before skipping paid
work. New material replaces the old green check with a blocked check and asks
for a collaborator's `/protocol-b review`; no model is called automatically.
A failed cache-history check also blocks. A current, unchanged completed review
still consumes no additional review round.

If posting a completed report fails, the completed verdict remains in the App
record and original artifact. A final report with a form error returns feedback
to the reviewer for correction. Every unsuccessful final submission remains in
the artifact and in the worker's pending obligations, including concurrent final
calls captured before diagnostics. Malformed corrections cannot remove earlier
objections. A valid correction must retain each fresh blocking finding or
explicitly disposition its full ID. If correction is interrupted, the union of
delivered substantive findings and unresolved prior dispositions remains
blocking in the recorded incomplete review. An invalid submission cannot resolve
an earlier objection. Each worker has its own pending set, so one worker's
resolution cannot erase the other's disagreement. Runtime
records saying no model reviewed the PR do not consume automatic review rounds.

Each completed verdict is atomically checkpointed before any report comment is
posted. Working-comment delivery cannot discard a delivered final verdict.
If a report comment contains an objection that never reached an authenticated
App record, the gate preserves it as an explicitly unverified report-comment
claim, with its original ID, comment location and hash. This does not authenticate
its asserted model identity or grant approval. It requires review or its own
admin decision; overriding only missing-review scope does not erase it. App-only
findings whose report comments failed can still receive exact-head admin decisions.

A report comment can also reopen an existing finding through its prior
dispositions. If that occurrence is absent from its corresponding App envelope,
the gate records a separate `comment-COMMENTID-HASH` claim linked to the original
finding. An older resolution of the original ID does not resolve the later
occurrence. The claim, original ID and comment provenance are available in
`read_history` before review or override processing. An exact prior entry already
covered by its App envelope is not duplicated; a later completed review can
explicitly resolve the occurrence claim. Comments remain unverified allegations,
including when their author is the workflow bot.


Before either ordinary acceptance or an override, the gate reconciles outstanding
App-recorded findings and report-comment claims, including an interrupted later
round. Unmatched comments are unverified allegations, not model authentication.
They need a disposition or their own explicit admin decision; accepting only
missing scope cannot erase them. Retained acceptances receive a scoped supplement
when they have not addressed a newly recorded objection. The final publication
rechecks these obligations even after an otherwise successful decision.

Report delivery is recorded separately from the reviewer's verdict. A failed
delivery is retried at finalization after checking whether the exact original
comment already arrived. If it still fails, the App record names the original
run artifact and withholds merge; it does not claim the report is on the PR.
Optional reuse-metadata failure does not suppress the report delivery attempt.
A scoped supplement retains its original-review identity independently of that
optional metadata. No paid verdict is replaced with an empty failure record.

A later run may reconcile the exact original comment by its saved body hash.
If only a compact App record remains and that comment is absent, publication
stays blocked until the full original report is recovered from its run artifact.
The compact record is never reposted as the original prose, source list or notes.
Failure-report delivery uses the same guarded path, so one worker's notification
failure cannot prevent the other worker's actual final result from being collected.

A scoped supplement inherits outstanding publication obligations from every
retained proof review in its chain. Its own delivered report does not satisfy
those obligations. The gate checks the original comment hashes and withholds
merge until each original report has arrived. Malformed final-output containers
are treated as diagnostic data; failure processing is isolated per worker so
it cannot interrupt collection of the peer reviewer's verdict.


## Contribution package checkers

A package under `research/contributions/<name>/` may carry its own entry point,
`check_all.py`. No pull-request workflow runs it, and a fork's own runs are not
evidence for the exact head, so reviewers previously had nothing they could
cite for such a package's tables.

The preparation job, which holds no App or provider secret, now tries to supply
that execution before the reviewers start. It is best effort: any step below
can leave no completed run, and the review proceeds regardless. It runs no
checker for a
[carry-over](#carry-over-after-a-merge-of-the-default-branch), which calls no
reviewer.

1. It lists the packages the pull request touches, both names of a rename
   included, that have `check_all.py` at the head. More than three is refused
   and none is run.
2. It requires `.github/workflows/contribution-checks.yml` at the head to match
   the hash pinned in the gate. A branch that predates the workflow, or changes
   it, runs nothing; update the branch from `main`.
3. It creates the branch `codex/protocol-b-checks/<PR>/<head SHA>` at the head,
   unless it exists, and dispatches the workflow there once per package. A ref
   that points anywhere else is never used or moved.
4. It waits up to 80 minutes for the runs and records their outcome. No error
   in this step can fail the job or stop the review: a missing, failed or late
   run is recorded, and the reviewers see whatever exists. The job's own
   360-minute limit still applies. If the wait for a checker exceeds it, no
   review starts. Two gate runs that overlap can each dispatch the same
   package; the newest run is the one used. A run that already
   exists for the package at that head, including a failed or cancelled one,
   is never dispatched again; after an infrastructure failure a maintainer
   re-runs that run by hand.

The workflow has read-only permissions and uses no secret, deployment
environment or repository script. It fetches the dispatched commit with the
job's read-only token, which is not left in the repository configuration and is
never visible to the checker, and stages it in a separate folder by writing each blob of the
commit's tree byte for byte, verifying each against its Git name. It does not
use the checkout or `git archive` for this: both apply attributes from the
commit under test (`export-ignore`, `export-subst`, `ident`, `eol`, filters), so
a package's own `.gitattributes` could otherwise make the checker run on bytes
other than the ones reviewers read. Symbolic links are staged as links, a path
that would pass through a staged link is refused, and submodule entries are
skipped. It then runs `python3 -B check_all.py` from the
package folder inside `bwrap`: no network, the inherited environment cleared
(only `PATH`, `LC_ALL`, `HOME` and `PYTHONDONTWRITEBYTECODE` are set), an
unprivileged user, the staged commit mounted read-only at `/repo`, and a
private `/tmp`. The limit is 60 minutes. The runner image's `/usr` tree is
visible, which includes Python 3 and Node; nothing can be installed. A checker
must therefore read only committed files, write only under `/tmp`, and need no
network.

Because these are `workflow_dispatch` runs on the exact head in this repository,
`read_ci_job` accepts them. A passing run shows only that `check_all.py` exited
zero on that commit. The reviewer still reads the checker to establish what it
verifies before recording table coverage.

For an outside author this step runs only after that run's admission, so the
existing size and quota limits bound how often it can be triggered. The
scheduled cleanup deletes a reserved branch once its pull request is closed and
its runs have finished.

A change to the workflow runs its self-test on the pull request and needs the
pin in the gate updated in the same change. The self-test builds a fixture
commit whose `.gitattributes` sets `export-subst`, `export-ignore`, `ident` and
`eol=crlf`, stages it with the same staging program, and runs a checker that
fails unless every staged byte equals the committed byte, the tree is
read-only, the network is unreachable and no runner variable is visible. It
does not exercise the dispatch branch's package-name validation.

## Light profile

The light profile limits automatic repetition; both approved reviewers still
review the complete applicable scope. It applies to outside contributors and
to complete documentation diffs of at most five files and 200 added/deleted
lines. Its ordinary-documentation allowlist is README.md, CREDITS.md,
THIRD_PARTY_NOTICES.md, docs/building.md and docs/research-guide.md.
All other documentation retains the full profile, including unclassified new
paths. This excludes gate policy, manuscript/release policy and research records
such as docs/theorem-application-audit/ and docs/quartic-9625/verification/reviews/.
Renames, incomplete patches, manuscript/record changes and mixed code changes
do not qualify through the focused-documents rule. The separate outside-author
rule still applies to every outside contributor without reducing review scope.

An outside contributor's first attempt may use the bounded unattended admission
path described above. A refused or already-consumed attempt needs a write
collaborator's `/protocol-b review` before further model calls. One paid round
runs both missing reviewers and may pass
normally if the review requirement is met. Otherwise the author can repair the
change, and a maintainer chooses what happens next. Automatic pushes do not
start a second paid round. A write collaborator may deliberately request another
round with `/protocol-b review`; only an admin may decide a finding or incomplete
scope item through the existing exact-head override command. There is no implicit
acceptance, no change to required computations, and no reduction in review budget.

The count includes authenticated started rounds, even if interrupted or originally
requested explicitly, across heads and force-pushes. Reusing a completed review
does not consume another round. Current-head, dependency, history and policy
checks still govern reuse. The artifact, App record and summary identify the
profile and count. The full profile retains its four-automatic-round limit.


## Lean profile

This profile is retired. It applied to pull requests confined to the audited
Lean roots `lean/ZInQ/`, `ThirdParty/GreenTao/` and `ZInQKernel/`, and it
waited for the hosted workflow "Kernel Lean build and audit" to build and
audit the exact head. On 22 December 2026
[#211](https://github.com/elliotglazer/diophantine-z-q/pull/211) moved the
Lean project to the repository root and deleted that workflow, its contract
file and those three folders.

What the gate does now:

- No pull request is eligible for the profile. The preparation job still
  runs. Its Lean step waits for nothing and records `eligible: false`. Its
  second step still runs the contribution package checkers.
- The two kernel jobs are no longer required computations. The job "Lean
  proof sources and statements" of the Headline workflow is one. It checks
  the Lean sources against `scripts/lean/inputs.sha256`, the statements and
  the import graph, and it compiles no Lean.
- No hosted job builds the Lean project. A pull request that changes it uses
  [owner-attested Lean evidence](#owner-attested-lean-evidence).
- The scheduled cleanup no longer looks for the reserved branches under
  `codex/protocol-b-kernel/`. None exists, and nothing reachable creates one.
- The profile's code stays in the workflow file, unreachable, until a later
  gate change removes it.


## Owner-attested Lean evidence

The Lean project is at the repository root. `lakefile.toml` defines it, its
sources are under `src/` and `comparator/`, and it builds on the `openai/math`
library at the commit in `openai-math.rev`. Measured on the owner's machine on
21 December 2026, the library has 16,146 modules and takes about 30 core-hours
and 49 GB to build, and the independent check of the headline theorem peaks at
38 GiB of memory. GitHub's standard runners have 4 cores, 16 GB of memory and
a six-hour limit, so no hosted runner configured for this repository builds
this project. The Headline workflow checks the sources against a list of
hashes and compiles nothing.

For this project the gate accepts a record of a build and an independent
kernel check that a repository admin ran outside GitHub and posted on the pull
request. The gate checks the record against what it reads from the repository
itself, and "What the gate checks" below lists those checks. That the run
happened, and that it was isolated, is the admin's attestation. Every summary
that uses a record says so.

### When it applies

The lane applies to any pull request that changes, removes or renames a file
of the Lean project:

- a file under `src/`, `comparator/` or `scripts/lean/`;
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` or `openai-math.rev`
  at the root.

Either side of a rename counts. So does a file that takes the place of one of
the three folders, and a file named `lakefile.lean`, `openai-math` or `.lake`
at the root. Letter case is ignored here, so `Lakefile.lean` and `Src/A.lean`
count too. So does any path under a top folder that differs from `scripts` by
letter case alone, such as `Scripts/other.py`, because item 3 below refuses
every head that tracks one. The rule is as wide as the folders on purpose. A pull request
that changes one comment in one script under `scripts/lean/` waits for a
record, because the record names that script. A pull request that changes
only a file named `README.md` under one of the folders is in the lane too. No
record binds that file, so the record the pull request already has stays
valid. The review profile
is chosen as before, and every file in the pull request gets that profile's
ordinary review.

Without a valid record for the head's build inputs the gate calls no model.
There are two places where it stops:

1. **Unattended admission.** The mechanical screen refuses an outside
   contributor's pull request in this lane with the reason
   `lean_owner_evidence`. It reserves no allowance and makes no triage call.
   Such a pull request gets no unattended review at all. The route is an
   admin's record first, then a collaborator's `/protocol-b review`.
2. **The review itself.** The check reads "Lean review awaits owner-attested
   build evidence for this head" and gives the reason. No reviewer is called.

An admin's override of reviewer findings needs the record too. It cannot stand
in for the build attestation.

A review or an override in this lane also waits until every other required
check has passed on the head. The check then reads "Lean review waits until
every other required check has passed on this head", and no reviewer is
called. An accepted pull request can therefore merge at once.

### The command

````text
/protocol-b lean-evidence <full-head-SHA>
```json
{ one lean-evidence/v2 record }
```
````

The comment holds that line, one fenced `json` block with one object, and
nothing else. It is at most 48 KiB. It must come from a current repository
admin and be unedited, by the rule for override comments above. A comment
from anyone else is skipped whatever it holds, so nobody else's comment can
supply a record or stand in for an admin's. What a person with write access
can do to an admin's own comment is under "What a record cannot show".

The record's schema is `lean-evidence/v2`. A `lean-evidence/v1` record was
made for the layout before the Lean project moved to the repository root. The
gate refuses it by name, in a new review and in the reading that would reuse
an earlier decision.

The gate reads the admins' comments from the newest back. It stops at the
first one that is a record or may have been one:

- a record that was edited is refused;
- a comment that starts with the command and is not a well-formed record is
  refused, whether it was edited or not;
- a comment that names the command elsewhere in its text and was edited is
  refused, because what it said when it was posted is unknown.

In each case no older record stands in. Post a new record. An unedited admin
comment that only mentions the command inside other text never was a record,
and the gate passes over it. The gate asks GitHub once per account in each
reading whether that account is an admin, and it asks again in the next
reading.

The comment starts no review. GitHub lists a run of this workflow for it with
every job skipped. It is an ordinary discussion comment, so the next review
reads it and must cover it. Post it before requesting the review. The newest
admin record on the pull request decides. A later record that reports a failed
run therefore blocks, for as long as its comment stays as it was posted.
"What a record cannot show" says who can change that, and how an admin
withdraws a record for good.

### What the gate checks

1. **Base.** The pull request targets the default branch, its base is the
   current tip, and the head contains it.
2. **Build inputs.** The gate hashes one line `mode blob<TAB>path` for every
   bound file, sorted by path. The bound files are the files under three
   folders, except those named `README.md` as said below, and four root
   files. It
   requires the record to carry the same folders, root files, unbound name,
   file count and SHA-256. The folders are `src/`, `comparator/` and
   `scripts/lean/`. The root files are `lakefile.toml`, `lake-manifest.json`,
   `lean-toolchain` and `openai-math.rev`. `lakefile.toml` names `src` and
   `comparator` as the project's only source folders, and the scripts under
   `scripts/lean/` fetch the library and run the project's own checks. One
   kind of path under the folders is left out: a regular file whose name is
   exactly `README.md`, at any depth. The record carries that name in the
   field `unbound_names`. On 23 December 2026 the default branch had three
   such files, `src/README.md`, `comparator/README.md` and
   `scripts/lean/README.md`, and the binding named the other 1,467 files.
   Each folder is read as its own Git subtree, and an incomplete listing is
   refused. Every folder and every root file must exist as what it is. A
   symbolic link, a submodule, an entry that is neither a regular nor an
   executable file, or a control character in a path is refused. That holds
   for an entry named `README.md` too, so a link or a submodule cannot use the
   name. Letter case counts, so `readme.md` is bound like any other file.

   A file named `README.md` can be left out because of item 4. The record's
   staged tree must be exactly the binding. So, according to the record, the
   folder that was built held no file of that name. A build that needs such a
   file fails there, and item 8 refuses the record of a run that did not pass.
   A build that would read such a file when present ran without it. Either way
   the build that the record attests used
   the bound files alone. A change to a `README.md` cannot change that build,
   so it needs no new one. The gate reads all this from the record and cannot
   see the folder, as "What a record cannot show" says. The gate refuses a
   record that was made while these files were bound, with the reason that it
   binds its inputs by another rule.
3. **Reserved names.** A head that tracks `lakefile.lean`, `openai-math` or
   `.lake` at the root is refused. Lake can read a `lakefile.lean` in place of
   `lakefile.toml`. `lakefile.toml` takes the library from `openai-math/lean`
   and its packages from below that folder, and `.lake` holds build outputs.
   `.gitignore` keeps `openai-math` and `.lake` untracked. A tracked file at
   one of these names would be read by the build while no record binds it, so
   a gate change must bind the name first. A head is refused as well when it
   tracks a name that differs by letter case alone from a reserved name, a
   bound root file, `src`, `comparator`, `scripts` or `scripts/lean`. Examples
   are `Lakefile.lean`, `Src/` and `scripts/Lean/`. On a checkout that ignores
   letter case, Lake would read such a file as the project's own. The attested
   build runs on Linux from a staged tree and would not.
4. **Staged tree.** The attested build runs on a staged tree that holds
   exactly the bound files, each with its Git mode, and nothing else from the
   repository. The record repeats the binding as `build.staged_tree`,
   recomputed from a walk of every file in that folder with no path left out,
   so one extra file changes it. A file named `README.md` is not a bound file,
   so by that walk a staged tree that holds one is not the binding. The gate
   refuses a
   record whose staged tree is not the binding.
5. **Built commit.** The commit the record says it built must be readable
   through this repository, have the tree the record states, and have the
   same build inputs as the head. GitHub also serves a commit that exists
   only in a fork, so the reading does not show that the commit is on a
   branch here. Nothing depends on that, because the gate recomputes the
   commit's tree and build inputs itself.
6. **Pins.** The gate reads two pins from the head and the record must repeat
   each one. The library commit is the one 40-character commit ID in
   `openai-math.rev`. The toolchain is the one line of `lean-toolchain`. A
   head whose file names no single value is refused. Both files are bound
   files too, so a changed pin also changes the binding.
7. **Targets.** The record's theorems must be exactly the
   [registered targets](lean-targets/README.md), with the registered statement
   files' hashes. The gate also hashes those files on the default branch and
   refuses the record if one differs from its pin.
8. **Run facts.** Status `passed`. Lake exit code 0. Zero error lines, `sorry`
   lines, rebuilt library modules, differences in the library tree, and missing
   or changed patched files. The axioms printed by the build and the axiom
   records in the export are equal and within `propext`, `Classical.choice` and
   `Quot.sound`. The checker's three verdict lines agree with the record's
   counts, and the wrong-type control was rejected. The build had no network
   and did not run as root, the toolchain was unchanged, and the clean
   verifier's wall checks passed before and after. The record names the
   SHA-256 of each log list, the SHA-256 of the checker, the compiler and the
   exporter, and the clean verifier's Mathlib commit. The counts must come
   from the checker's export mode, where the count without a request equals
   the count of the compared solution. Counts from its olean mode differ by
   one and would be refused.
9. **Changed files.** Both reviewers are given GitHub's list of the pull
   request's changed files, and GitHub can serve another list while a run
   reads it. The base and the head cannot change. Before any reviewer is
   called, the gate lists every bound folder and root file at both commits.
   This listing includes the files named `README.md` that no record binds.
   The files that differ must be exactly the ones the list gives as
   added or changed, and each of those rows must carry the blob the head has.
   The files that the base has and the head lacks must be exactly the ones
   the list gives as removed, or as the earlier name of a renamed file. A
   change of mode alone is a difference. A list that fails this stops the run
   with no model call, and an override does not pass it. Item 1 makes the
   pull request's diff the difference of the two trees. The result depends on
   the two commits alone, so the gate does not compare again when it reads
   the record later.

Three sets of files differ, and the record keeps them apart:

- **Bound.** The binding names every file of the Lean project at the head
  except files named `README.md`.
  One of them is `scripts/lean/inputs.sha256`, the project's own list of
  source hashes. The binding therefore fixes that list, and the gate no
  longer pins or counts it separately.
- **Listed.** `scripts/lean/inputs.sha256` lists most of the bound files with
  their SHA-256, 1,442 of the 1,467 on 23 December 2026. The Headline job
  checks on a hosted runner that the sources at the head equal the list. That
  job compiles nothing, and its result is no build evidence.
- **Compiled.** The attested build compiles the modules that the default
  targets of `lakefile.toml` reach. A bound file is not thereby a compiled
  file, and a compiled declaration is not thereby one that the independent
  checker replayed.

### What the record's fields mean

The gate checks the form of every field below. The truth of each is the
operator's attestation.

- `base_at_run`. The default-branch tip when the run fetched the head.
- `pins.library_inventory_sha256`. The SHA-256 of the operator's list of the
  frozen library build, one line per file with its size and hash.
- `build.library_modules_rebuilt`. Library modules that Lake compiled during
  the run. Zero means the frozen build was reused whole.
- `build.dependency_tree_entries_same` and `build.dependency_tree_differences`.
  After the build the operator lists every file of the build's library copy
  again and compares the list with the frozen library's. The first field
  counts equal entries. The second counts entries that differ, are missing or
  are new.
- `build.patched_package_files`. The frozen library build holds package
  files that were patched when the library was prepared, 761 for the commit
  pinned on 22 December 2026. The operator's list has each one's hash after
  patching. After the build each is hashed again, and `matched`, `missing`
  and `changed` count the results. This is a check of the library copy. The
  staged tree is a check of the project's own files, and neither replaces the
  other.
- `isolation.build_network` and `isolation.build_uid`. The build runs in a
  new network namespace that has no interface. Before the build, a request
  to GitHub from inside that namespace must fail, which the record states as
  `net=unreachable`. The second field is the numeric user of the build, which
  is not root.
- `isolation.toolchain_unchanged_and_root_owned`. `yes` when, after the build
  and after the export, every file of the pinned toolchain and of the
  exporter had the hash in a list that root made before the run, and root
  owned it. The build user could not have replaced one.
- `isolation.clean_guest_wall_check_before` and `..._after`. The counts of
  passed and failed checks of one script, run in the clean verifier before
  the registered statement is compiled and again after the comparison. It
  checks that the verifier's user is not root and has no privileged group or
  passwordless `sudo`, that no host drive is mounted or can be mounted, that
  no host program can be started and none is on the `PATH`, that the
  environment holds no token, key or secret, and that the home holds no Git
  credentials, no SSH keys and no candidate code.
- `isolation.clean_mathlib_commit`. The Mathlib commit of the clean verifier.
- `theorems[].request_sha256`. The SHA-256 of the request, which is the
  checker input the clean verifier exported from the registered
  `RequestedBound.lean` before the proof export entered it.
- `theorems[].export_sha256` and `export_bytes`. The proof export that the
  build produced and the clean verifier checked.
- `theorems[].declarations`. The checker's own counts for the export alone,
  for the request, and for the export when compared with the request.
- `tools_sha256` and `log_lists_sha256`. The file hashes of the checker, the
  compiler and the exporter in the clean verifier, and for each stage the
  SHA-256 of a list of that stage's log files with their hashes. The logs
  stay on the operator's machine.

### When the gate reads the record again

The gate reads the record when a review, an override or a carry-over starts.
It compares the changed files with the two commits only at that point
(item 9). At each of the following steps, it repeats the checks on the record
(items 1 through 8):

1. after the reviewers finish, before the decision;
2. before an override is applied and its comment is posted;
3. before the App check is published;
4. before a completed review of the same head is left in force on an
   automatic event, both for a collaborator's pull request and, in the
   admission step that ends the run early, for an outside contributor's;
5. when `/protocol-b merge` is processed;
6. at merge readiness, immediately before the gate merges.

At step 4 the gate reads again for the completed review it reuses. If a
later successful check exists for the head, such as an admin override of an
incomplete review, the gate reads again for that check's record too.

A decision holds only while the newest admin record is the same one, by
comment, SHA-256, commits, inputs, pins and tool hashes. A newer admin record,
an edit, a deleted comment, a lost admin role, a moved default branch or a
changed registered statement file each end the acceptance. The check then
fails with the reason, and nothing merges. At steps 5 and 6 the successful
check already exists, so the gate withdraws it. The check keeps its
decisions, its conclusion becomes a failure, and its summary begins with the
reason. A new acceptance of that head needs a valid record and a new review
command. A later head can be accepted by the carry-over of the next section.

A request that GitHub refuses fails the run and decides nothing about the
record. A reading that comes back incomplete is treated differently. After a
truncated listing, a page limit, an incomplete list of changed files or a
spent read budget the gate cannot show that the record still holds, so it
counts the record as one that no longer holds. A new review command recovers
from that.

For an outside contributor's pull request the admission step reads through a
client that sends only reads and counts them against a limit of 240. Whether
a comment was edited is known only from a GraphQL query, so that client sends
one fixed query for this reading and counts it too. It still refuses every
other request that is not a read. A failed reading there replaces the
completed review's check with a blocked one, and a collaborator must request
a new review.

The gate never asks GitHub for a deferred merge in this lane, because GitHub
would merge later without reading the record. If the required checks are not
ready at the merge, the gate stops, and the same command is posted again once
they have passed. After a carry-over, which no command started, a
collaborator comments `/protocol-b review` instead.

### Carry-over after a merge of the default branch

A moved default branch ends an acceptance in this lane, because item 1
requires the head to contain the current tip. The contributor then merges the
default branch into the pull request, and that makes a new head. When the
merge changed nothing that was reviewed or built, the gate can decide the new
head by itself, with no review command and no model call. This is a
carry-over.

**What starts it.** A completed run of Research checks or Headline, or the
hourly schedule. The routing job first looks for an outside contributor's
pull request, as before. If that search fails, the job fails as before and
looks no further. If it chooses none, a second search looks at up to eight
open pull requests: first any whose head the completed run built, then the
rotating window that the unattended lane uses. The second search writes
nothing and spends at most 120 reads of its own. Any failure in it ends it
for this run and chooses nothing: a request that GitHub refuses, an answer it
cannot use, a spent budget. Only a runner that cannot write the search's own
record fails the job. It also chooses nothing while a run of this
workflow that a comment or a manual dispatch started is queued or running
anywhere in the repository. Otherwise it chooses the first pull request for
which all of this holds:

- it is open, is not a draft and targets the default branch, and its author
  has write access;
- its head has no review check from the required App;
- a round pointer comment on it names a recorded decision, and the newest
  decision so named holds a completed review by each reviewer whose reuse
  binding names the diff that the pull request has now;
- its changed files are listed in full and touch the Lean project;
- the default branch's ruleset requires every computation check that the gate
  names, and every required check except the review check has passed on its
  head.

This choice spares runs that could carry nothing over. It decides nothing.
The review job reads everything again.

The search looks for a running command once. A command can still arrive
afterwards. The review job of every run takes the pull request's lock, and
GitHub keeps one waiting run per lock: when another run starts to wait, it
cancels the one that was waiting. So a carry-over run can, rarely, displace a
person's command that was waiting behind another run for the same pull
request, as a second command can. That command then has to be posted again.

A run that a pull request event starts is not a carry-over. It follows the
automatic path, and the review check it leaves on the head ends the matter
here like any other. Each of the 153 runs of this workflow that a pull request
event started from 17 to 23 December 2026 (UTC) ended as a startup failure,
before any job. In that state a new head has no review check until a command
or one of the two events above brings the gate to it. A carry-over depends on
that state. Once pull request events start runs again, the run that such an
event starts leaves a review check on a new head unless it ends before it
creates one, and then nothing is carried over to that head.

Between the routing job and the review job, the preparation job runs as for
every routed pull request. It dispatches no contribution package checker for
a pull request chosen this way, because no reviewer would read the result.

**What the review job does.** A run counts as a carry-over run when one of
the two events started it, its event has no `pull_request` entry and no
`comment` entry, it holds no admission record of the unattended lane, and the
pull request's author has write access. A run of the unattended lane holds that
record. If its author has gained write access since the admission, it is no
carry-over run, and the review job decides it as it did before carry-overs
existed. A carry-over run first checks three things again: the head
has no review check from the App, the changed files are listed in full and
touch the Lean project, and every other required check has passed. If one
fails it writes nothing, so a later run can still decide. Otherwise it
creates the check and follows the path of a collaborator's
`/protocol-b review`, except that it calls no model, never uses the editorial
rule, and accepts only under the conditions below. It reads the record for
this head (items 1 through 8), compares the changed files (item 9), and
chooses the completed reviews by the rules of
[Review continuity](#review-continuity-and-source-access-limitations). It
accepts only when all of this holds:

1. No comment on the pull request is an override command, whoever wrote it
   and whichever head it names. No decision of the App that the gate finds
   for this pull request applied an override. It finds the decisions on this
   head, those on every head that one of the gate's report comments names,
   and those that a round pointer names. An override whose command was
   deleted later, at a head that none of these lead to, is not seen. That is
   within the trust that [Documented limits](#documented-limits) places in
   collaborators.
2. A completed, accepting review by each reviewer can be reused for this head.
   That needs the same workflow file and reviewer instructions, and a reuse
   binding that holds: the pull request's diff, the passages the reviewer read
   and the files bound whole are unchanged.
3. No reviewer has to answer new discussion or an earlier finding first.
4. Both reviews are saved in one earlier decision of the App for this pull
   request. That decision applied no override, and it used a Lean record.
5. The record read now is that same record with the same inputs. Every field
   of its identity equals the earlier decision's, except the head and the
   base of the pull request. The comment, the record's SHA-256, the built
   commit, the input hash, the pins, the theorems and the tool hashes are
   therefore equal, and no bound file differs between the earlier head and
   this one.
6. When the gate reads the discussion once more before deciding, the two
   reviews meet the review requirement for this head, and still no comment is
   an override command.

The earlier decision need not be a successful check. When the default branch
moved during a round, that round's check failed for this reason, and it still
holds the two completed reviews.

If a condition fails, the check reads "No acceptance was carried over to this
head" with the reason, and a collaborator may comment `/protocol-b review`.
The other stops of this lane read as they do after a review command. A
carry-over run that fails after it created its check, for instance on a
failed read of GitHub before finalization, leaves a failed check with the
error. That check can hold the completed reviews the run had chosen for
reuse, as after a review command that failed. A run that fails before it
created its check leaves nothing, and a later run can still decide.

Nobody asked a carry-over run for a review. So finalization adds no
incomplete-review item to a check that such a run leaves without accepting.
Every other run is finalized as before. After a refusal or one of these stops
the check holds no review, and no round pointer names it. It offers nothing
to override: an override needs the App's records of both reviewers on the
head, and this check holds none. An admin's override command for such a head
therefore fails. The check of that command's run is finalized as before and
records the two scope items, as on a head that has no review check at all. So
what an admin could already accept when neither review ran is unchanged.

The gate decides a head this way at most once: any review check on the head
ends it, whatever that check says. A record posted later does not bring the
gate back to that head.

An acceptance by carry-over follows the ordinary path from there. The gate
reads the record again before the decision, before the check is published and
at merge readiness, and it merges only a head that contains the default
branch's current tip. The check summary and the round summary comment say
that no model was called, and name the earlier check and the head it decided.
The saved decision names both under `carried_over`. The saved round marker
has the trigger `carry-over` and counts as no round. The run posts its round
pointer once the six conditions hold, so a later carry-over can find this
decision. Its last readings of the head, the review policy and the record
follow. If one of them fails, the pointer names a failed check that holds the
two reviews, as after a review command whose round failed that late.

What a carry-over does not show: what the default branch brought in outside
the pull request's diff was not reviewed here. The same is true of a review
command that reuses both reviews. A pull request for which GitHub did not
serve every patch has no reuse binding, so nothing is carried over for it.

### Rules retired with the old layout

Until 22 December 2026 the Lean project was a package under `qualitative/`,
and two rules took changed files out of the reviewers' required scope.

- **The reduced scope.** The proof bodies of changed Lean modules of the
  package were outside the required scope when a record covered them.
- **The exact-copy rule `new-exact-copy/v1`.** A new file under `src/` whose
  bytes equalled an entry of the package's input list was outside the
  required scope, and the gate did not send its patch.

Neither rule exists now. The record removes no changed file from the required
scope. The reviewers read every changed hunk of the Lean project, proof bodies
included, and the gate sends the patch of every changed file unless the whole
packet is too large and all patches are deferred. A later gate change may
bring back a reduced scope for modules that a record covers. It needs its own
review.

No decision saved under either rule is reused. The gate reuses a report or a
decision only when the workflow file and the reviewers' instruction file are
the ones it was made under, and the change that retired the two rules altered
both. A pull request that was accepted before that change gets a new review.
As a second barrier the gate refuses by name a saved decision that carries
the exact-copy rule's field, and the check then says that the acceptance was
made under a retired rule that left some changed files unread.

### Reuse across pushes

A record names the head it was posted for, but the gate accepts it by build
inputs. A push that changes only files outside the Lean project, or a merge of
the default branch that changes no bound file, needs no new build and no new
comment. Any change to a bound file voids the record. That includes a comment
in a script under `scripts/lean/` and a document under `src/` such as
`src/NOTICE`. A change to a file named `README.md` does not void the record,
because no record binds it. The pull request that makes it is still in the
lane, needs a valid record for its head, and gets the ordinary review of every
changed file.

A record carries the number of its pull request, so a comment copied from
another pull request is refused. One run can still back a record on each of
several pull requests. The condition is that the pull request's build inputs
and pins equal those of the commit the run built. The operator writes one
record for each pull request from the same logs, each with its own number,
and the gate checks each like any other record.

### What a record cannot show

- **That the run happened.** The verdict lines are rebuilt from the record's
  own counts. They show that a record is complete and consistent. They do not
  show that it is true. The logs stay on the owner's machine, and the record
  carries the hashes of their lists.
- **Isolation.** The network, user and wall-check facts are reported by the
  operator. So is `build.staged_tree`: the operator's program computes it from
  the folder it built, and the gate cannot see that folder.
- **More than the registered theorem.** According to the record, the checker
  replayed each registered theorem and the declarations it depends on. Other
  declarations in the built modules were only compiled. Only
  `ZInQ.DegreeBound.headline_bounded` is registered. The default targets also
  build other theorems, among them `ZInQ.Mazur.conjecture_false` and
  `ZInQ.Hilbert10.rationals_undecidable`. No record compares one of those
  with a statement written apart from the proof until a gate change registers
  it.
- **The mathematics of library proofs.** No person or model reviews them.
- **A change after publication.** The gate does not withdraw a check it has
  already published when a record changes later. It reads the record only
  when a run reaches one of the steps listed above: after an event on the
  pull request, or in a carry-over for a head that has no review check yet.
  The hourly run does not return to a finished review. Its own merge paths read
  the record again. A person who merges by hand must look for a newer record
  first. So must a person who turns on GitHub's auto-merge for the pull
  request, because GitHub then merges on the published check alone.
- **A write that fails.** The gate replaces or withdraws a check with one
  write. If GitHub does not accept that write, or cannot be read at all, the
  run fails and nothing merges, but the earlier check stays as it was.
- **A deleted comment.** The gate cannot see a comment that was deleted. An
  admin comment edited so that it no longer names the command reads the same
  as one that never was a record. In both cases an older valid record for
  the same build inputs decides again.
- **Other people with write access.** GitHub lets anyone with write access
  edit or delete another person's comment. Such a person cannot supply a
  record, because the gate refuses an edited comment. They can block a
  record by editing it. They can also remove an admin's newer record, and
  an older valid record for the same build inputs then decides again. To
  withdraw a record for good, an admin edits or deletes every record on the
  pull request for those build inputs. A newer record that reports a failed
  run withdraws the older ones only while it stays.
- **Fetched inputs.** The gate compares the two pins with the head. It does
  not fetch the library. That the build used exactly that library commit and
  toolchain, and that the library copy was the frozen one with its patched
  files unchanged, is the operator's attestation.

The record comment is the admin's acceptance of the pins it names, as pinned
and unreviewed sources. No other comment or file carries that acceptance. A
changed pin changes a build input, so the old record stops applying, and the
new record is the acceptance of the new pin.

Three commits can differ, and the summary names each one: the head named on
the command line, the commit the record says it built, and the default
branch's commit when the run started. The gate accepts a record at a later
head only through equal build inputs. It never treats the command's head or
the recorded base as the reviewed head or base.

One fixed statement carries these limits, the admin's name, the comment, the
record's SHA-256, the three commits, the two pins, the input hash, the
checker's hash and the clean verifier's Mathlib commit. It appears in the App
check summary, in the round summary comment and in an override's acceptance
comment, whether or not the decision accepts. The App record keeps the same
provenance and the same limits without the record body. The statement says
what the record reports. What each reviewer read is in that reviewer's report.

### What the reviewers do

Each reviewer that runs receives the record as `lean_owner_evidence`. A report
that the gate reuses from an earlier round was written with that round's
record. Every record must name the same registered theorems and statement
files, which are fixed in the gate. The reviewers read the registered
statement files and decide whether those state what the pull request claims.
They compare the pull request's own statement file and documents with the
registered statement, and check the listed axioms. When the pull request and
its documents claim no theorem, the reviewers say so. They still read the
registered statement files and check the listed axioms, and only the
comparison has nothing to compare.

They review every changed file in full under the ordinary rules. The record
removes none from the required scope. For the Lean project that means every
changed hunk, proof bodies too, with the earlier side of a renamed or removed
file, and the inspection of each hunk for execution and environment effects.
The source of the pinned fetched library is outside the required scope, and
nothing else is. A changed pin is still a changed file, so the reviewers say
where the new pin points and whether that origin is the expected one. A
changed toolchain whose new source was not inspected is an incomplete-scope
item, as the reviewers' instructions say for every pull request.

### Producing a record

1. Fetch the head by commit ID. Check the pins before running anything from
   the pull request.
2. Stage a tree that holds exactly the files the binding names, each with
   its Git mode. Stage no file named `README.md` from the three folders. Walk
   every file in the staged folder and leave no path out. The walk counts a
   `README.md` like any other file, so a staged one changes the result.
   Compute the file count and the hash from that walk and record them as
   `build.staged_tree`. A program of the project that requires a `README.md`,
   as `scripts/lean/check_source.py` does, cannot pass inside the staged
   tree.
3. Build offline, as an unprivileged user, against a disposable copy of the
   frozen library. Require zero rebuilt library modules, an identical
   library tree afterwards, and no missing or changed patched file.
4. Export the theorem. In a separate clean verifier that never holds candidate
   code, compile the registered statement files from the default branch, then
   run the checker in export mode alone, in comparison, and on the wrong-type
   control.
5. Write the record. It names the checker, the compiler and the exporter by
   SHA-256 and the clean verifier's Mathlib commit. It names no machine,
   personal path or account.
6. Have a second reader check the logs against the record before it is posted.
   By the owner's decision of 21 December 2026, the agent that ran the build
   may post the record from the owner's account once the run has passed and
   the other agent has read the logs.

The program that produces a record is not in the repository yet. Until it is,
the fields mean what "What the record's fields mean" above and the gate's
validator say.

### Limits

- One machine and one operator produce the records. A larger hosted runner
  that writes the same record format can replace the attestation. The gate
  would then verify a workflow run in place of an admin's comment.
- A record shows nothing about a file named `README.md`. The attested build
  ran in a folder without one. As far as these files go, a build of a full
  checkout can differ from it only if some file of the project reads a
  `README.md` and still succeeds without it. The reviewers inspect every
  changed hunk of the Lean project for such effects, and no record does.
- Every change to a bound file needs a new build and a new record. On
  22 December 2026 the offline build of 1,437 project modules against the
  frozen library took 24 minutes on the owner's machine, and the independent
  replay of the export of four theorems took 14 minutes with a peak of
  38 GiB.
- One theorem is registered. A record says nothing about the meaning of any
  other theorem the project states. Registering one is a gate change with its
  own review.
- The record removes nothing from the reviewers' required scope, so a pull
  request with many changed Lean files costs a full reading. A change to the
  Lean project alone gets the standard context budget of 400,000 estimated
  tokens for each reviewer. Changed Lean files that do not fit within it end
  in an incomplete-scope item, and the round does not accept.
- The folders, the root files, the unbound name, the reserved names, the pin
  locations and the
  targets are constants in the gate. A change of layout or a new theorem needs
  a gate change first, with its own review.
- Whether the lane applies is decided from GitHub's list of the pull
  request's changed files, and the reviewers are given that list. For the
  files of the Lean project, the gate compares the list with the base and the head
  before any reviewer is called, as item 9 of "What the gate checks"
  describes. A list that names no file of the Lean project does not enter the
  lane and is not compared, and no path outside the Lean project is compared.
  For those, the gate reads the list once in a run, compares its length with
  the pull request's count, and reads the head again when the reviewers have
  finished. A head that changes and changes back within one run could leave
  such a list out of step with the reviewed head. That holds for every pull
  request, in every profile. A later gate change should take the whole list
  from the base and head commits.
