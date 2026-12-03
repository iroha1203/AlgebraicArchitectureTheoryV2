//! サブコマンドのヘルプ文言（AC3 統一 CLI）。

pub const HELP: &str = "ArchSig: check inputs and answer questions from Atom definitions, Law and ArchMap.
Usage: archsig <check|run|reobserve|digest|inspect|evidence|impact|law-fibers|tla|version> [options]
  check       Validate inputs without computing questions; saving is optional
  run         Compute answers; saving is optional
  reobserve   Evaluate previous and current inputs in one process
  digest      Print vocabulary manifests and canonical SHA-256 digests
  inspect     Inspect definitions/law/archmap declarations or saved result directories
  evidence    Verify selected atoms or whole ArchMap against local source bytes
  impact      Compute AAT Ch.19.2 invalidation cone Cone(Delta) from stale local files
  law-fibers  Check an explicitly enumerated finite evaluation table
  tla         Export ArchSig models to TLA+ (.tla/.cfg/mapping) or ingest TLC logs into ArchMap
  version     Print product and semantics versions as JSON
Use archsig help COMMAND (or COMMAND --help) for options.
Common options: --project FILE, --format json|pretty|human, --max-file-bytes N,
  --timeout DURATION, --jobs N, --verbose, --progress, --flag=value.
Run/reobserve options: --detail concise|full, --shigure-limit KEY=N.
Example (no files are written):
  archsig run --atom-definition counter.atoms.json --law counter.law --archmap counter.archmap.json --ask 'n=evaluate(CountCheck.amount,s=@v/s)'
--help, -h: show help; --version: show version.";

pub const RUN_HELP: &str = "Usage: archsig run --atom-definition D --law L --archmap A --ask 'ID=QUESTION' [options]
  --atom-definition D      Atom definition file (required unless --project, repeatable)
  --law L                  Law file (required unless --project)
  --archmap A              Observations file (required unless --project)
  --ask 'ID=QUESTION'      Question (repeatable; quote $ references)
  --ask-file PATH          Read one question per line (`-` for stdin; ignores blanks and # comments)
  --project FILE           Explicit archsig.project/1 manifest JSON
  --out NEW_DIRECTORY      Save full result and inputs (optional; never overwrite by default)
  --create-parents         Create missing parent directories for --out
  --overwrite              Safely replace an existing --out directory after staging
  --no-fsync               Skip fsync calls when writing --out artifacts
  --reuse DIRECTORY        Recheck an earlier result (optional)
  --root REPO_DIR          Resolve relative triage file paths for 1-based line numbers (optional)
  --format MODE            Output format: json (default), pretty, or human
  --detail LEVEL           Output detail level: concise (default for SHIGURE stdout) or full
  --max-file-bytes N       Bound input/artifact file reads in bytes (default: 67108864)
  --timeout DURATION       Bound execution wall-clock time (e.g. 500ms, 10s, 2m, 1h)
  --jobs N                 Parallel workers for SHIGURE wave evaluation (default: 1)
  --shigure-limit KEY=N    Override a SHIGURE resource limit (e.g. max_bigint_bits=16384, max_poly_terms=16384, max_buchberger_pairs=4096; repeatable)
  --verbose, --progress    Print execution phase and question progress to stderr
  --help, -h               Show this help
Answers and warnings: stdout; execution errors: stderr.
Exit: 0 established, 1 refuted, 2 undetermined, 64 usage, 65 invalid input,
69 unsupported version, 70 internal, 74 I/O, 124 timeout, 130 SIGINT, 141 broken pipe, 143 SIGTERM.
Example:
  archsig run --atom-definition counter.atoms.json --law counter.law --archmap counter.archmap.json --ask 'n=evaluate(CountCheck.amount,s=@v/s)'";

pub const REOBSERVE_HELP: &str = "Usage: archsig reobserve [--before-atom-definition D ...] [--before-law L] --before-archmap A --before-ask 'ID=QUESTION' --atom-definition D --law L --archmap A --ask 'ID=QUESTION' [options]
Omitted --before-atom-definition or --before-law inherits the current-side files.
Supports --ask-file PATH, --before-ask-file PATH, --alignment JSON, --out NEW_DIRECTORY,
--create-parents, --overwrite, --no-fsync, --format json|pretty|human, --detail concise|full,
--max-file-bytes N, --timeout DURATION, --jobs N, --shigure-limit KEY=N, --verbose, --progress.
The output contains separate previous and current evaluations. Exit status reflects the current evaluation or an execution failure.";

pub const CHECK_HELP: &str =
    "Usage: archsig check --atom-definition D --law L [--archmap A] [--out NEW_DIRECTORY] [options]
  --atom-definition D      Atom definition file (required unless --project, repeatable)
  --law L                  Law file (required unless --project)
  --archmap A              Observations file (optional)
  --project FILE           Explicit archsig.project/1 manifest JSON
  --out NEW_DIRECTORY      Save checked declarations and inputs (optional)
  --create-parents         Create missing parent directories for --out
  --overwrite              Safely replace an existing --out directory
  --no-fsync               Skip fsync calls when writing --out artifacts
  --format MODE            Output format: json (default), pretty, or human
  --max-file-bytes N       Bound input file reads in bytes (default: 67108864)
  --timeout DURATION       Bound validation wall-clock time (e.g. 500ms, 10s, 2m, 1h)
  --jobs N                 Worker threads (accepted as common option; default: 1)
  --verbose, --progress    Print execution progress to stderr
  --help, -h               Show this help
Validation status: stdout; execution errors: stderr.
Example: archsig check --atom-definition counter.atoms.json --law counter.law";

pub const DIGEST_HELP: &str = "Usage: archsig digest --atom-definition D [--atom-definition D ...] [options]
  --atom-definition D      Atom definition file (required unless --project, repeatable)
  --project FILE           Explicit archsig.project/1 manifest JSON
  --format MODE            Output format: json (default), pretty, or human
  --max-file-bytes N       Bound input file reads in bytes (default: 67108864)
  --timeout DURATION       Bound digest wall-clock time (e.g. 500ms, 10s, 2m, 1h)
  --jobs N                 Worker threads (accepted as common option; default: 1)
  --verbose, --progress    Print progress to stderr
  --help, -h               Show this help
Print checked vocabulary manifests and canonical SHA-256 digests directly without bootstrap Law files.";

pub const INSPECT_HELP: &str = "Usage:
  archsig inspect --atom-definition D [--law L] [--archmap A] [options]
  archsig inspect --project FILE [--format MODE] [options]
  archsig inspect --result DIR [--answer ID ...] [--evidence] [--format MODE] [options]
Options:
  --atom-definition D      Atom definition file (repeatable)
  --law L                  Law file (optional; inspect ordinary & SHIGURE declarations)
  --archmap A              ArchMap file (optional; inspect snapshots, subjects & missing slots)
  --project FILE           Explicit archsig.project/1 manifest JSON
  --result DIR             Saved result directory containing result.json
  --answer ID              Select specific answer ID from saved result (repeatable)
  --evidence               Include full proof/node evidence in --result output
  --format MODE            Output format: json (default), pretty, or human
  --max-file-bytes N       Bound input/result file reads in bytes (default: 67108864)
  --timeout DURATION       Bound inspect wall-clock time (e.g. 500ms, 10s, 2m, 1h)
  --jobs N                 Worker threads (accepted as common option; default: 1)
  --verbose, --progress    Print progress to stderr
  --help, -h               Show this help";

pub const EVIDENCE_HELP: &str =
    "Usage: archsig evidence --archmap A --atom SNAPSHOT/ATOM [--source ID=FILE ...] [options]
       archsig evidence --archmap A --root REPO_DIR --all [--source ID=FILE ...] [options]
       archsig evidence --project FILE --root REPO_DIR --all [options]
Options:
  --archmap A              ArchMap JSON (required unless --project)
  --project FILE           Explicit archsig.project/1 manifest JSON
  --root REPO_DIR          Repository root for local source verification
  --all                    Verify all sources and observed atoms under --root
  --atom ID                Select snapshot/atom (repeatable, distinct unless --all)
  --source ID=FILE         Bind a source ID to a local file (repeatable, distinct)
  --format MODE            Output format: json (default), pretty, or human
  --max-file-bytes N       Bound file reads in bytes (default: 67108864)
  --timeout DURATION       Bound verification wall-clock time (e.g. 500ms, 10s, 2m, 1h)
  --jobs N                 Parallel source hashing workers for --all (default: 1)
  --verbose, --progress    Print progress to stderr
  --help, -h               Show this help
Expand explicit references or verify the whole ArchMap against local SHA-256, UTF-8 byte spans and line ranges.
Revision provenance, coverage, meaning and Law fidelity remain reading obligations.
Result: stdout; errors: receipt JSON/text on stderr. No files are written.
Exit: 0 all fresh / verified, 1 stale evidence (--all), 64 usage, 65 invalid input, 70 internal, 74 I/O,
124 timeout, 130 SIGINT, 141 broken pipe, 143 SIGTERM.";

pub const FIBERS_HELP: &str = "Usage: archsig law-fibers --table TABLE [options]
  --table TABLE            Explicit finite evaluation table JSON (required)
  --format MODE            Output format: json (default), pretty, or human
  --max-file-bytes N       Bound table file read in bytes (default: 67108864)
  --timeout DURATION       Bound check wall-clock time (e.g. 500ms, 10s, 2m, 1h)
  --jobs N                 Worker threads (accepted as common option; default: 1)
  --verbose, --progress    Print progress to stderr
  --help, -h               Show this help
Compute counterexamples, partitions and descent on the supplied table.
Complete enumeration and faithful equality tokens are caller obligations; no Law DSL evaluation.
Result: stdout; errors: receipt JSON/text on stderr. No files are written.
Exit: 0 adequate on table (including vacuous), 1 counterexamples, 64 usage,
65 invalid input, 70 internal, 74 I/O, 124 timeout, 130 SIGINT, 141 broken pipe, 143 SIGTERM.";

pub const IMPACT_HELP: &str = "Usage: archsig impact --atom-definition D --law L --archmap A --root REPO_DIR [--ask 'ID=QUESTION' ...] [options]
  --atom-definition D      Atom definition file (required unless --project, repeatable)
  --law L                  Law file (required unless --project)
  --archmap A              ArchMap file (required unless --project)
  --root REPO_DIR          Repository root to check for stale observed facts (required)
  --ask 'ID=QUESTION'      Question to classify against Cone(Delta) (repeatable)
  --ask-file PATH          Read one question per line (`-` for stdin)
  --source ID=FILE         Override a source ID path (repeatable, distinct)
  --project FILE           Explicit archsig.project/1 manifest JSON
  --format MODE            Output format: json (default), pretty, or human
  --max-file-bytes N       Bound file reads in bytes (default: 67108864)
  --timeout DURATION       Bound impact analysis wall-clock time (e.g. 500ms, 10s, 2m, 1h)
  --jobs N                 Parallel source hashing workers (default: 1)
  --verbose, --progress    Print progress to stderr
  --help, -h               Show this help
Extract stale observed Atom set Delta against --root, compute the Ch.19.2 invalidation cone Cone(Delta),
and classify affected vs unaffected Atoms, Laws, and questions.
Exit: 0 complete, 64 usage, 65 invalid input, 70 internal, 74 I/O,
124 timeout, 130 SIGINT, 141 broken pipe, 143 SIGTERM.";

pub const VERSION_HELP: &str = "Usage: archsig version (or archsig --version) [--format json|pretty|human]\nPrint product and semantics versions.";

pub const TLA_HELP: &str = "Usage:
  archsig tla export --atom-definition D --law L --archmap A --reading R --out DIR [options]
  archsig tla ingest --mapping MAP.json --tlc-log TLC.log --archmap A --out OUT.archmap.json [options]

Export options (ArchSig -> TLA+):
  --atom-definition D      Atom definition file (required unless --project, repeatable)
  --law L                  Law file (required unless --project)
  --archmap A              ArchMap file (required unless --project)
  --project FILE           Explicit archsig.project/1 manifest JSON
  --reading R              Target reading name (required)
  --snapshot ID            Target snapshot ID (optional if ArchMap has 1 snapshot)
  --subject ID             Target subject ID (optional if snapshot has 1 subject of entity)
  --module NAME            TLA+ module name (default: <reading>_<snapshot>)
  --bound FIELD=MIN..MAX   Explicit finite integer bound for Z state field (repeatable)
  --param ACT.P=MIN..MAX   Explicit finite integer bound for Z change parameter (repeatable)
  --check-deadlock BOOL    Enable/disable TLC deadlock check (default: true)
  --out DIR                Output directory for .tla, .cfg, and tla-mapping.json (required)

Ingest options (TLA+/TLC -> ArchSig):
  --mapping MAP.json       archsig.tla-mapping/1 JSON emitted by tla export (required)
  --tlc-log TLC.log        Captured TLC model checker stdout/stderr log (required)
  --archmap A              Base archsig.archmap/2 JSON to extend (required)
  --root DIR               Base directory for relative Location.path entries (optional)
  --snapshot-id ID         Snapshot ID for ingested TLC facts (default: tla_<module>)
  --record-entity QNAME    Optional ArchSig entity QName for raw finite-check metrics
  --record-subject ID      Optional subject ID for --record-entity (default: rec_<snapshot>)
  --out FILE               Output enriched archsig.archmap/2 path (required)

Common options: --create-parents, --overwrite, --no-fsync, --format json|pretty|human, --max-file-bytes N, --timeout DURATION, --jobs N, --verbose, --progress.
Exit: 0 complete, 64 usage, 65 invalid/missing prerequisite or incomplete TLC log, 69 unsupported format/semantics/construct, 70 internal, 74 I/O, 124 timeout, 130 SIGINT, 141 broken pipe, 143 SIGTERM.";
