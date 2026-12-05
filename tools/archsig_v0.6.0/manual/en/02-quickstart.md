# Chapter 2: Quickstart

This chapter walks you through verifying your extracted release bundle and running your first end-to-end verification via **Path A (AI agent + bundled SKILL, recommended)** or **Path B (direct CLI execution)**.

---

## 2.1 Verify the Bundle & CLI

Set absolute paths for the extracted bundle (`bundle`) and a writable working directory (`work`). Keep `work` outside your target repository's source tree, or inside a `.gitignore`-excluded directory.

```sh
bundle='/path/to/extracted-bundle'
work='/tmp/archsig-quickstart'
cli="$bundle/bin/archsig"          # Use "$bundle/bin/archsig.exe" on Windows
skill="$bundle/skills/archsig-observe"

mkdir -p "$work"
"$cli" version
```

A healthy installation exits with code `0` and prints JSON similar to the following (`version` reflects your installed binary):

```json
{"product":"archsig","version":"0.6.0","semantics":["archsig/0.6.0"]}
```

You can inspect all commands and options at any time without input files:

```sh
"$cli" --help
"$cli" help run
```

---

## 2.2 Run the Bundled Smoke Test (Optional)

To verify that the binary and all bundled sample assets work in your environment, run the bundled verification script. No Python or external runtime is required:

```sh
sh "$skill/scripts/verify-assets.sh" "$cli" "$work/verify-assets"
```

When all checks pass and exit with `0`, your bundle is ready to use.

---

## 2.3 Path A (Recommended): Start with an AI Agent + Bundled SKILL

In day-to-day engineering, you do not need to hand-author JSON snapshots or Law DSL files. Instead, point your AI coding agent to the bundled SKILL (`skills/archsig-observe/SKILL.md`).

### 1. Provide the four paths to your AI agent

- Bundled SKILL: `<bundle>/skills/archsig-observe/SKILL.md`
- CLI executable: `<bundle>/bin/archsig`
- Target repository: `/path/to/your-repo` (pinned commit or branch)
- Working directory: `/path/to/work-dir` (outside the target repo, or inside a `.gitignore`-excluded directory)

### 2. Frame your request using the 4-tuple

Give your agent a concise four-part prompt:

```text
Follow <bundle>/skills/archsig-observe/SKILL.md using <bundle>/bin/archsig,
and write all generated artifacts under /tmp/archsig-work.

Target repository: /path/to/your-repo (scope: billing logic under src/billing/)
1. Current implementation: Observe invoice finalization and cancellation operations and state updates.
2. Rules (Laws) to preserve: Finalized invoices must not be modified; total amounts must remain non-negative.
3. Allowed changes: Adjusting discount coefficients and state-transition guards is allowed.
4. Goal: Verify whether the current code satisfies the rules and propose repair candidates if any violation is found.
```

The agent follows the SKILL workflow—creating schemas, observing code, running ArchSig, verifying source freshness—and pauses only at explicit human decision points. See [Chapter 3 (Using the Bundled SKILL)](03-bundled-skill.md) for details.

---

## 2.4 Path B: Run a Complete CLI Cycle Directly

To integrate ArchSig into scripts/CI or see how each subcommand works, run a full cycle using the bundled minimal workflow example under `skills/archsig-observe/assets/cli-workflow/`.

> The bundled assets are fictional minimal examples for testing tool behavior.

```sh
sample="$skill/assets/cli-workflow"
```

### Step 1: Compute the schema digest (`digest`)

Obtain the namespace, version, and canonical SHA-256 digest of the Atom definition. Law and ArchMap files pin this digest:

```sh
"$cli" digest --atom-definition "$sample/workflow.atoms.json" --format pretty
```

### Step 2: Statically validate the three inputs (`check`)

Check syntax, types, versions, digests, and cross-references without running queries yet:

```sh
"$cli" check \
  --atom-definition "$sample/workflow.atoms.json" \
  --law "$sample/workflow.law" \
  --archmap "$sample/workflow.archmap.json" \
  --format human
```

Valid inputs exit with code `0`.

### Step 3: Inspect declarations and missing observations (`inspect`)

List declared vocabularies, rules, snapshots, subjects, and unobserved slots:

```sh
"$cli" inspect \
  --atom-definition "$sample/workflow.atoms.json" \
  --law "$sample/workflow.law" \
  --archmap "$sample/workflow.archmap.json" \
  --format human
```

### Step 4: Run queries and save full results (`run`)

Run queries using a project manifest (`project.json`) and an asks file (`queries.asks`). Supplying an unused `--out` directory saves the full `result.json` alongside a snapshot of all inputs:

```sh
"$cli" run \
  --project "$sample/project.json" \
  --ask-file "$sample/queries.asks" \
  --format human \
  --out "$work/run-1"
```

This single `run` mixes value evaluation (`evaluate`), rule checking (`check`), SHIGURE preservation and parametric solving (`shigure_preservation` / `shigure_solve`), and missing-slot tracking (`needed($sh_solve_miss)`). Because `sh_solve_miss` depends on an unobserved value, the command exits with `2` (`partial`), while `need_sh` reports the exact missing observation slots.

### Step 5: Extract a specific answer and full evidence (`inspect --result`)

```sh
"$cli" inspect --result "$work/run-1" --answer sh_solve_ok --evidence --format human
```

### Step 6: Verify source freshness (`evidence --all`)

Verify that every recorded file SHA-256 and UTF-8 byte span in the ArchMap matches the current files on disk:

```sh
"$cli" evidence \
  --archmap "$sample/workflow.archmap.json" \
  --root "$sample" \
  --all \
  --format human
```

When all files match, ArchSig returns `all_fresh: true` (exit `0`). Modified files produce exit `1` with `stale_atoms`.

### Step 7: Compare before and after a change (`reobserve`)

After updating code and recording a new snapshot, compare both revisions in one command:

```sh
"$cli" reobserve \
  --before-archmap "$sample/workflow.archmap.json" \
  --before-ask 'bal=check(Workflow.balanced,bind.s=@v1/acc1)' \
  --before-ask 'sh=shigure_solve(Workflow.adjust,snapshot=v1,bind.Ledger=@v1/acc2)' \
  --atom-definition "$sample/workflow.atoms.json" \
  --law "$sample/workflow.law" \
  --archmap "$sample/workflow-v2.archmap.json" \
  --ask 'bal=check(Workflow.balanced,bind.s=@v1/acc1)' \
  --ask 'sh=shigure_solve(Workflow.adjust,snapshot=v1,bind.Ledger=@v1/acc2)' \
  --format human \
  --out "$work/reobserve-1"
```

You have now completed the full lifecycle: `digest` -> `check` -> `inspect` -> `run` -> `evidence` -> `reobserve`.

---

Previous: [Chapter 1: Overview & Core Concepts](01-overview.md) | [Index](README.md) | Next: [Chapter 3: Using the Bundled SKILL (`archsig-observe`)](03-bundled-skill.md)
