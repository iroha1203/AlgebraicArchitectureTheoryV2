"""Read committed Formal sources and focused-check receipts. Never run Lean or change Git."""
import argparse
import hashlib
import io
import json
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

CONFIG = ("lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json")


def git(*args, data=None):
    return subprocess.check_output(["git", *args], input=data)


def commit(ref):
    return git("rev-parse", "--verify", "--end-of-options", ref + "^{commit}").decode().strip()


def merge_base(base, head):
    return git("merge-base", base, head).decode().strip()


def changed(start, head):
    raw = git("diff", "--no-renames", "--name-status", "-z", start, head,
              "--", "Formal", "Formal.lean", *CONFIG)
    fields = raw.decode().split("\0")[:-1]
    return dict(zip(fields[1::2], fields[::2]))


def header(source):
    """Read the repo's one-import-per-line headers, skipping nested Lean comments."""
    deps = set()
    imported = False
    depth = 0
    for line in source.splitlines():
        code = []
        pos = 0
        while pos < len(line):
            # Inside block comments, the second dash of --/ starts the closing delimiter.
            if depth:
                marker = re.search(r"/-|-/", line[pos:])
                if not marker:
                    break
                depth += 1 if marker[0] == "/-" else -1
            else:
                marker = re.search(r"/-|--", line[pos:])
                if not marker:
                    code.append(line[pos:])
                    break
                code.append(line[pos:pos + marker.start()])
                if marker[0] == "--":
                    break
                code.append(" ")
                depth = 1
            pos += marker.end()
        line = "".join(code).strip()
        if not line or line in ("module", "prelude"):
            continue
        match = re.fullmatch(r"(?:(?:public|private|meta)\s+)*import\s+([\w.']+)", line)
        if not match:
            if re.match(r"(?:(?:public|private|meta)\s+)*import\b", line):
                raise ValueError(f"unsupported import: {line}")
            return deps, False
        imported = True
        module = match[1]
        if module == "Formal" or module.startswith("Formal."):
            deps.add(module.replace(".", "/") + ".lean")
    if depth:
        raise ValueError("unterminated block comment in import header")
    return deps, imported


def snapshot(rev):
    # Batch object reads also work for historical heads in a different worktree.
    files = {}
    for row in git("ls-tree", "-rz", rev, "--", "Formal", "Formal.lean", *CONFIG).split(b"\0"):
        if row:
            meta, path = row.decode().split("\t", 1)
            if path.endswith(".lean") or path in CONFIG:
                files[path] = meta.split()[2]
    data = io.BytesIO(git("cat-file", "--batch", data="".join(
        oid + "\n" for oid in files.values()).encode()))
    graph, hashes, shared, heartbeats = {}, {}, set(), {}
    for path, oid in files.items():
        found, kind, size = data.readline().decode().split()
        if (found, kind) != (oid, "blob"):
            raise ValueError(path)
        raw = data.read(int(size))
        data.read(1)
        hashes[path] = hashlib.sha256(raw).hexdigest()
        if path in CONFIG:
            continue
        source = raw.decode()
        graph[path], imports_only = header(source)
        if imports_only or "AxiomAudit" in Path(path).with_suffix("").parts:
            shared.add(path)
        heartbeats[path] = len(re.findall(r"\bset_option\s+maxHeartbeats\b", source))
    return graph, hashes, shared, heartbeats


def reachable(graph, roots):
    seen = set(roots)
    todo = list(seen)
    while todo:
        for path in graph.get(todo.pop(), ()):
            if path not in seen:
                seen.add(path)
                todo.append(path)
    return seen


def impact(rev, paths, graph):
    reverse = defaultdict(set)
    for path, imports in graph.items():
        for dep in imports:
            reverse[dep].add(path)
    missing = set(paths) - graph.keys()
    if missing:
        raise ValueError(f"unknown targets at {rev}: {sorted(missing)}")
    affected = reachable(reverse, paths)
    return dict(rev=rev, including_self={p: len(reachable(reverse, [p])) for p in paths},
                union_count=len(affected), affected=sorted(affected))


def receipts(directory):
    rows = defaultdict(list)
    if directory is not None:
        if not directory.is_dir():
            raise ValueError(f"not a directory: {directory}")
        for path in sorted(directory.glob("*.json")):
            if path.name.endswith(".running.json"):
                continue
            row = json.loads(path.read_text(encoding="utf-8"))
            if isinstance(row, dict) and isinstance(row.get("target"), str):
                rows[row["target"]].append((path.name, row))
    return rows


def match_receipt(candidates, sha, inputs):
    if not candidates:
        return dict(status="missing")
    current = [(name, r) for name, r in candidates
               if r.get("sha256") == sha]
    if not current:
        return dict(status="source_changed")
    if len(current) != 1:
        return dict(status="ambiguous", candidates=[name for name, _ in current])
    name, row = current[0]
    seconds = row.get("seconds")
    result = dict(log=name, seconds=seconds, exit=row.get("exit"), options=row.get("extra_options"))
    required = ("source_after", "exit", "seconds", "extra_options", "has_sorry_dependency")
    if any(row.get(key) is None for key in required):
        return dict(status="incomplete", **result)
    if (row.get("source_after") != sha or row.get("source_unchanged", True) is not True
            or type(seconds) not in (float, int) or not 0 < seconds <= 30
            or type(row.get("exit")) is not int or row["exit"] != 0
            or row.get("extra_options") != [] or row.get("has_sorry_dependency") is not False
            or row.get("performance_gate_pass", True) is not True):
        status = "check_failed"
    elif (row.get("inputs_sha256") != inputs or row.get("exploratory_only")
          or row.get("downstream_source_recheck_required")):
        status = "verify_inputs"
    else:
        status = "matched"
    return dict(status=status, **result)


def report(base, head, peers, directory):
    graph, hashes, shared, options = snapshot(head)
    start = merge_base(base, head)
    changes = changed(start, head)
    paths = {p for p in changes if p.endswith(".lean") and p not in CONFIG}
    base_changes = changed(start, base) if start != base else {}
    removed = paths - graph.keys()
    logs = receipts(directory)
    entries = {}
    for path in sorted(paths - shared - removed):
        deps = reachable(graph, [path])
        missing = deps - graph.keys()
        if missing:
            raise ValueError(f"{path}: unavailable dependencies {sorted(missing)}")
        inputs = sorted((p, hashes.get(p)) for p in deps.union(CONFIG))
        digest = hashlib.sha256(json.dumps(inputs).encode()).hexdigest()
        row = match_receipt(logs[path], hashes[path], digest)
        drift = sorted(base_changes.keys() & deps.union(CONFIG))
        if drift:
            row.update(status="sync_required", changed_on_base=drift)
        change = "added" if changes[path] == "A" else "modified"
        entries[path] = dict(change=change, sha256=hashes[path], inputs_sha256=digest,
                             dependency_count=len(deps) - 1, **row)
    overlap = {}
    for peer in peers:
        other = commit(peer)
        common = changed(merge_base(base, other), other).keys() & paths
        if common:
            overlap[other] = sorted(common)
    pending = [p for p, r in entries.items() if r["status"] != "matched"]
    return dict(base=base, merge_base=start, head_in_base=start == head,
                head=head, tree=git("rev-parse", head + "^{tree}").decode().strip(),
                shared=sorted(paths & shared), removed=sorted(removed), overlap=overlap,
                maxHeartbeats_hits={p: options[p] for p in sorted(paths - removed) if options[p]},
                count=len(entries), max_seconds=None if pending else max(
                    (r["seconds"] for r in entries.values()), default=None),
                pending=pending, files=entries)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="mode", required=True)
    scan = modes.add_parser("impact", help="estimate reverse import reach before editing")
    scan.add_argument("rev")
    scan.add_argument("paths", nargs="+")
    check = modes.add_parser("report", help="inventory the final diff and compare local logs")
    check.add_argument("base")
    check.add_argument("head")
    check.add_argument("--peer", action="append", default=[], help="other PR head fetched locally")
    check.add_argument("--receipts", type=Path)
    args = parser.parse_args()
    if git("rev-parse", "--show-prefix").strip():
        parser.error("run from the repository root")
    if args.mode == "impact":
        rev = commit(args.rev)
        result = impact(rev, args.paths, snapshot(rev)[0])
    else:
        result = report(commit(args.base), commit(args.head), args.peer, args.receipts)
    print(json.dumps(result, ensure_ascii=False, indent=2, allow_nan=False))
    return int(bool(result.get("head_in_base") or result.get("pending") or result.get("overlap")))


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        print(f"lean_pr: {exc}", file=sys.stderr)
        raise SystemExit(2) from exc
