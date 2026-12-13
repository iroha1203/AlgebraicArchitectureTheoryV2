import csv
import itertools
import json
from collections import defaultdict
from fractions import Fraction as F
from itertools import product


def shadows(study, base):
    points = list(itertools.product(range(2), repeat=3))

    def name(v):
        return "p" + "".join(map(str, v))

    axes = ["xy", "yz", "xz"]
    rays = {}
    for ab in axes:
        a, b = map("xyz".index, ab)
        for i, j in itertools.product(range(2), repeat=2):
            rays[ab + str(i) + str(j)] = [v for v in points if v[a] == i and v[b] == j]
    scenes = {
        "ghost": {"xy": "1001", "yz": "1001", "xz": "0110"},
        "xyyz": {"xy": "1001", "yz": "1001"},
        "yzxz": {"yz": "1001", "xz": "0110"},
        "xyxz": {"xy": "1001", "xz": "0110"},
        "white": dict.fromkeys(axes, "1111"),
        "whitea": dict.fromkeys(axes, "1111"),
        "whiteb": dict.fromkeys(axes, "1111"),
    }
    for axis in axes:
        pics = scenes["ghost"].copy()
        pics[axis] = "1001" if pics[axis] == "0110" else "0110"
        scenes["flip" + axis] = pics
    for scene, pics in scenes.items():
        root = base / scene
        root.mkdir(exist_ok=True)
        req = {
            ab + str(i // 2) + str(i % 2): int(count)
            for ab, img in pics.items()
            for i, count in enumerate(img)
        }
        alternatives = []
        for state in itertools.product([0, 1], repeat=8):
            if scene in ("whitea", "whiteb") and state[0] != int(scene == "whitea"):
                continue
            if all(
                sum(state[points.index(v)] for v in rays[k]) == c
                for k, c in req.items()
            ):
                alternatives.append("".join(map(str, state)))
        print(scene, alternatives)
        (root / "archsig.workspace").write_text(
            'workspace Gallery { root "."; schemas ["gallery.atoms"]; laws ["gallery.law"]; maps ["gallery.archmap"]; }\n'
        )
        (root / "gallery.atoms").write_text(
            'schema Gallery version 1 {\n  data Cell "tile" { Empty "empty"; Full "full"; }\n  entity Cube "Sculpture" {\n'
            + "".join(f'    {name(v)}: Cell "voxel {v}";\n' for v in points)
            + "  }\n}\n"
        )
        (root / "blank.csv").write_text("Empty," * 7 + "Empty\n")
        (root / "gallery.archmap").write_text(
            'archmap Studio using Gallery {\n  origin t specification via human_adopted note "synthetic input";\n  snapshot blank by t {\n    subject exhibit: Cube @ "blank.csv:1-1" {\n'
            + "".join(f"      {name(v)} = Cell.Empty;\n" for v in points)
            + "    }\n  }\n}\n"
        )
        rules = ""
        for k, c in req.items():
            eq = " + ".join(
                f"(if a.{name(v)} == Cell.Full then 1 else 0)" for v in rays[k]
            )
            rules += f"  invariant required {k}(a: Cube) {{ {eq} == {c} }}\n"
        if scene in ("whitea", "whiteb"):
            rules += (
                "  invariant required corner(a: Cube) { a.p000 == Cell."
                + ("Full" if scene == "whitea" else "Empty")
                + " }\n"
            )
        args = ", ".join(f"q{i}: Cell" for i in range(8))
        (root / "gallery.law").write_text(
            "law Shadow using Gallery {\n"
            + rules
            + "  change sculpt(a: Cube, "
            + args
            + ") {\n"
            + "".join(
                f"    allow a.{name(v)} = q{i} cost 1;\n" for i, v in enumerate(points)
            )
            + "  }\n}\n"
        )

        assert study.call(root, "lock", "lock")["verdict"] == "established"
        res = study.call(
            root,
            "solve",
            "solve",
            "--locked",
            "--no-cache",
            "--snapshot",
            "blank",
            "--change",
            "Shadow.sculpt",
            "--max-candidates",
            "256",
        )
        assert res["verdict"] == ("established" if alternatives else "refuted")
        assert len(alternatives) == (
            0 if scene == "ghost" else 2 if scene == "white" else 1
        )
        sols = []
        for cand in res.get("candidates", []):
            fields = {
                field["field"]: field["value"]["path"].split(".")[-1]
                for field in cand["payload"]["assignments"]
            }
            sols.append(
                "".join(str(int(fields.get(name(v)) == "Full")) for v in points)
            )
        assert sorted(sols) == sorted(alternatives), (sols, alternatives)


def bells(study, base):
    vertices = range(8)
    axes = [1, 2, 4]
    pairs = [(i, i + d) for d in axes for i in vertices if not i & d]

    def parity(n):
        return tuple(((n >> i) ^ (n >> j)) & 1 for i, j in pairs)

    fibres = defaultdict(list)
    for state in range(256):
        fibres[parity(state)].append(state)
    assert len(fibres) == 128
    assert all(len(f) == 2 and f[0] ^ f[1] == 255 for f in fibres.values())
    for state in [1, 254]:
        assert [edit for edit in range(256) if not any(parity(state ^ edit))] == [
            1,
            254,
        ]
        assert [
            edit
            for edit in range(256)
            if not any(parity(state ^ edit)) and not (edit & 1)
        ] == [254]
    print(
        "256 states =>",
        len(fibres),
        "fibres, each with two complements. Starting pair",
        fibres[parity(1)],
    )
    typ = "Fp(2)"

    def run(name, k, migration, freeze):
        ds = axes[:k]
        obs = (0,) * 12 if migration else parity(1)
        # x_i means 'flip i' starting at 0, y_i represents the post-transition bell, z_i its observed pre-transition state.
        s = (
            ["schema Cube version 1 {", '  entity Blocks "eight corners" {']
            + [f'    x{i}: {typ} "flip corner {i:03b}";' for i in vertices]
            + ["  }"]
        )
        l = ["law Restore using Cube {"]
        m = (
            [
                "archmap Display using Cube {",
                '  origin fixture specification via human_adopted note "repairs.py, flip bits initially zero and simulated parities";',
                "  snapshot before by fixture {",
                "    subject cube: Blocks {",
            ]
            + [f"      x{i} = 0 mod 2;" for i in vertices]
            + ["    }"]
        )
        for axis, d in enumerate(ds):
            s += (
                [f'  entity Side{d} "direction {d}" {{']
                + [
                    f'    y{i}: {typ} "after {i}"; z{i}: {typ} "before {i}";'
                    for i in vertices
                    if not i & d
                ]
                + ["  }"]
            )
            m += (
                [f"    subject face{d}: Side{d} {{"]
                + [
                    f"      y{i} = {obs[4 * axis + j]} mod 2; z{i} = {obs[4 * axis + j]} mod 2;"
                    for j, i in enumerate(i for i in vertices if not i & d)
                ]
                + ["    }"]
            )
            reads = ", ".join(f"p.y{i}, p.z{i}" for i in vertices if not i & d)
            l += [f"  expose view{d}(p: Side{d}) {{ reads {reads}; }}"]
            eqs = [
                f"p.y{i} == p.z{i} + b.x{i} + b.x{i + d} and p.y{i} == 0 mod 2"
                for i in vertices
                if not i & d
            ]
            l += [
                f"  invariant required dark{d}(b: Blocks, p: Side{d}) {{",
                "    " + " and\n    ".join(eqs),
                "  }",
            ]
        if migration:
            l += ["  invariant required first(b: Blocks) { b.x0 == 1 mod 2 }"]
        vs = range(1 if freeze else 0, 8)
        args = (
            ["b: Blocks"]
            + [f"p{d}: Side{d}" for d in ds]
            + [f"v{i}: {typ}" for i in vs]
            + [f"w{d}_{i}: {typ}" for d in ds for i in vertices if not i & d]
        )
        l += (
            ["  change flip(" + ", ".join(args) + ") {"]
            + [f"    allow b.x{i} = v{i} cost 1;" for i in vs]
            + [
                f"    allow p{d}.y{i} = w{d}_{i} cost 0;"
                for d in ds
                for i in vertices
                if not i & d
            ]
            + ["  }"]
        )
        m += ["  }"]
        folder = base / name
        folder.mkdir(exist_ok=True)
        for ext, lines in [("atoms", s), ("law", l), ("archmap", m)]:
            (folder / ("cube." + ext)).write_text("\n".join(lines) + "\n}\n")
        (folder / "archsig.workspace").write_text(
            'workspace Magic { root "."; schemas ["cube.atoms"]; laws ["cube.law"]; maps ["cube.archmap"]; }\n'
        )

        j = study.call(
            folder,
            "output",
            "solve",
            "--snapshot",
            "before",
            "--change",
            "flip",
            "--optimize",
            "scope",
            "--full-evidence",
            "--no-cache",
        )
        assert j["verdict"] == "established"
        proof = j["evidence"]["certificates"]["ariadne"]
        assert proof["verified"] and proof["algorithm"] == "ariadne_local_elimination"
        if name == "repair":
            assert {
                frozenset(x["support_edges"])
                for x in proof["obstruction_hyperedges"]
                if x["verified"]
            } == {frozenset(["cube.x0", f"cube.x{i}"]) for i in range(1, 8)}
        scopes = []
        for c in j["candidates"]:
            scope = {
                a["field"]
                for a in c["payload"]["assignments"]
                if a["subject"] == "cube" and a["value"]["v"] == "1"
            }
            scopes.append(scope)
        print("  ", [sorted(s) for s in scopes])
        edits = [
            edit
            for edit in range(256)
            if parity(edit)[: 4 * k] == obs[: 4 * k]
            and (not migration or edit & 1)
            and (not freeze or not edit & 1)
        ]
        minimal = [
            edit
            for edit in edits
            if not any(t != edit and (t & edit) == t for t in edits)
        ]
        assert sorted(sum(1 << int(a[1:]) for a in s) for s in scopes) == sorted(
            minimal
        )
        assert sorted(
            sum(1 << int(a.split(".x")[1]) for a in scope)
            for scope in proof["minimal_scopes"]
        ) == sorted(minimal)
        if migration:
            assert min((t).bit_count() for t in edits) == 2**k
            accum = 0
            for i in range(0, 8, 2**k):
                accum ^= ((1 << (2**k)) - 1) << i
                assert parity(accum)[: 4 * k] == obs[: 4 * k]
            assert accum == 255
        else:
            for n in fibres[obs]:
                assert all(not any(parity(n ^ t)) for t in edits)

    for args in [
        ("repair", 3, False, False),
        ("stuck", 3, False, True),
        ("one", 1, True, False),
        ("two", 2, True, False),
        ("three", 3, True, False),
    ]:
        run(*args)


def flags(study, D):
    def check(n, mode):
        root = D / f"{mode}{n}"
        root.mkdir(exist_ok=True)
        R = range(n)
        pairs = list(product(R, R))

        def bit(i, j):
            if mode == "lamp":
                return int((i - j) % n in (0, 1))
            if mode == "useless":
                return int(j in (0, 1))
            return 0

        if mode == "lamp":
            assert {sum(bit(i, j) for i in R) for j in R} == {2}
            assert {sum(bit(i, j) for j in R) for i in R} == {2}

        def a(i, j):
            return f"a{i}{j}"

        def b(i, j, t):
            return f"b{j}{t}{i}"

        cols = sorted({(j, bit(i, j)) for i, j in pairs})
        names = [a(i, j) for i, j in pairs] + [b(i, j, t) for j, t in cols for i in R]

        def write(file, s):
            (root / file).write_text(s + "\n")

        write(
            "archsig.workspace",
            'workspace Stage { root "."; schemas ["stage.atoms"]; laws ["stage.law"]; maps ["stage.archmap"]; }',
        )
        write(
            "stage.atoms",
            'schema Stage version 1 { entity Book "script slots" {\n'
            + "".join(f'  {k}: Fp(2) "{k}";\n' for k in names)
            + "} }",
        )
        write(
            "stage.archmap",
            'archmap Script using Stage { origin t specification via human_adopted note "blank script slots generated by repairs.py"; snapshot before by t { subject page: Book {\n'
            + "".join(f"  {k} = 0 mod 2;\n" for k in names)
            + "} } }",
        )
        eq = []
        for i in R:
            eq.append(" + ".join("p." + a(i, j) for j in R) + " == 0 mod 2")
        for j, t in cols:
            eq.append(" + ".join("p." + b(i, j, t) for i in R) + " == 1 mod 2")
        for i, j in pairs:
            if mode == "skip" and (i, j) == (0, 0):
                continue
            eq.append(f"p.{a(i, j)} == p.{b(i, j, bit(i, j))}")
        write(
            "stage.law",
            "law Duet using Stage {\n  invariant required consistent(p: Book) {\n    "
            + " and\n    ".join(eq)
            + "\n  }\n  change write(p: Book, "
            + ", ".join(f"x{k}: Fp(2)" for k in names)
            + ") {\n"
            + "".join(f"    allow p.{k} = x{k} cost 1;\n" for k in names)
            + "  }\n}",
        )
        o = study.call(
            root,
            "result",
            "solve",
            "--snapshot",
            "before",
            "--change",
            "write",
            "--full-evidence",
            "--no-cache",
            "--timeout",
            "12s",
        )
        good = mode in ("lamp", "skip") or n % 2 == 0
        assert o["verdict"] == ("established" if good else "refuted")
        if good:
            assert o["proof_scope"]["reevaluation_verified"]
            sol = {
                s["field"]: int(s["value"]["v"])
                for s in o["candidates"][0]["payload"]["assignments"]
            }
            for k in names:
                sol.setdefault(k, 0)
            assert all(sum(sol[a(i, j)] for j in R) % 2 == 0 for i in R)
            assert all(sum(sol[b(i, j, t)] for i in R) % 2 == 1 for j, t in cols)
            fails = [
                (i, j) for i, j in pairs if sol[a(i, j)] != sol[b(i, j, bit(i, j))]
            ]
            assert fails == ([(0, 0)] if mode == "skip" and n % 2 else [])
            print("fails", fails)
        else:
            assert o["evidence"]["certificates"]["empty_witness"]["verified"]

    for mode in ("quiet", "skip", "lamp", "useless"):
        check(5, mode)


def mixers(study, root):
    def solve(n, signs):
        name = f"ring{n}_" + "".join("m" if x == -1 else "p" for x in signs)
        folder = root / name
        folder.mkdir(exist_ok=True)
        (folder / "archsig.workspace").write_text(
            'workspace Studio { root "."; schemas ["mix.atoms"]; laws ["mix.law"]; maps ["mix.archmap"]; }\n'
        )
        (folder / "mix.atoms").write_text(
            'schema Mixer version 1 {\n  entity Tracks "basis of original songs" {\n'
            + "".join(
                f'    ch{i}: Q "track {i} gain"; goal{i}: Q "monitor {i} gain";\n'
                for i in range(n)
            )
            + "  }\n}\n"
        )
        law = ["law Playback using Mixer {"]
        for i in range(n):
            op = "+" if signs[i] == 1 else "-"
            law.append(
                f"  invariant required speaker{i}(p: Tracks) {{ p.ch{i} {op} p.ch{(i + 1) % n} == p.goal{i} }}"
            )
        args = ", ".join(f"g{i}: Q" for i in range(n))
        law.append(f"  change compose(p: Tracks, {args}) {{")
        for i in range(n):
            law.append(f"    fix p.goal{i}; allow p.ch{i} = g{i} cost 1;")
        (folder / "mix.law").write_text("\n".join(law + ["  }", "}"]) + "\n")
        maps = [
            "archmap Config using Mixer {",
            '  origin setup specification via human_adopted note "ideal sample-synchronous signed sum of electric signals, unit targets with muted input tracks";',
        ]
        for k in range(n):
            maps.extend(
                [f"  snapshot song{k} by setup {{", "    subject bank: Tracks {"]
            )
            maps.extend(f"      ch{i} = 0; goal{i} = {int(i == k)};" for i in range(n))
            maps += ["    }", "  }"]
        (folder / "mix.archmap").write_text("\n".join(maps + ["}"]) + "\n")
        results = []
        for k in range(n):
            d = study.call(
                folder,
                f"song{k}",
                "solve",
                "--snapshot",
                f"song{k}",
                "--change",
                "Playback.compose",
                "--full-evidence",
                "--no-cache",
            )
            if d["verdict"] == "refuted":
                results.append(None)
            else:
                assert d["verdict"] == "established", d["summary"]
                cand = d["candidates"][0]["payload"]
                assert cand["reevaluation_verified"]
                gains = {
                    x["field"]: F(int(x["value"]["num"]), int(x["value"]["den"]))
                    for x in cand["assignments"]
                }
                vec = [gains[f"ch{i}"] for i in range(n)]
                assert all(
                    vec[i] + signs[i] * vec[(i + 1) % n] == int(i == k)
                    for i in range(n)
                )
                results.append(list(map(str, vec)))
        expected = (-1) ** n
        for s in signs:
            expected *= s
        assert all((r is None) == (expected == 1) for r in results)
        print(name, results)
        return results

    checks = {}
    for n in (3, 4):
        for s in itertools.product([1, -1], repeat=n):
            checks["".join("+" if v == 1 else "-" for v in s)] = solve(n, s)
    assert sum(r is not None for group in checks.values() for r in group) == 44
    (root / "gains.json").write_text(json.dumps(checks, indent=2) + "\n")


def diagnosis(study, root):
    def test(n, minus, split, play):
        d = root / f"n{n}_invert{int(minus)}_{split}_play{int(play)}"
        d.mkdir(exist_ok=True)

        def put(name, body):
            (d / name).write_text(body + "\n")

        put(
            "archsig.workspace",
            'workspace Stage { root "."; schemas ["mix.atoms"]; laws ["mix.law"]; maps ["mix.archmap"]; }',
        )
        put(
            "mix.atoms",
            'schema Stage version 1 { entity Band "ring of tracks" {\n'
            + "".join(f' x{i}: Q "channel {i}";\n' for i in range(n))
            + "} }",
        )
        put("initial.csv", ",".join(["1"] * n))
        put(
            "mix.archmap",
            'archmap Hall using Stage { origin t specification via human_adopted note "synthetic input"; snapshot before by t { subject band: Band @ "initial.csv:1-1" { '
            + " ".join(f"x{i} = 1/1;" for i in range(n))
            + " } } }",
        )
        rules = []
        for i in range(n):
            sign = "-" if minus and i == n - 1 else "+"
            rules.append(
                f" invariant required pair{i}(b: Band) {{ b.x{i} {sign} b.x{(i + 1) % n} == {int(i == 0 and play)}/1 }}"
            )
        change = (
            " change mix(b: Band, "
            + ", ".join(f"v{i}: Q" for i in range(n))
            + ") { "
            + " ".join(f"allow b.x{i} = v{i} cost 1;" for i in range(n))
            + " }"
        )
        cut = split if split else n
        body = ["law First using Stage {", *rules[:cut], change, "}"]
        if cut < n:
            body += ["law Second using Stage {", *rules[cut:], "}"]
        put("mix.law", "\n".join(body))
        r = study.call(
            d,
            "out",
            "solve",
            "--snapshot",
            "before",
            "--change",
            "First.mix",
            "--diagnose",
            "--full-evidence",
            "--no-cache",
        )
        return r, r["evidence"]["certificates"]["derived_tor1"]

    with (root / "report.csv").open("w") as out:
        w = csv.writer(out, lineterminator="\n")
        w.writerow(
            [
                "n",
                "invert_last_input",
                "group_cut",
                "solo",
                "verdict",
                "checked_pairs",
                "Tor1_nonzero",
                "representative",
            ]
        )
        for n in range(3, 7):
            for minus in [False, True]:
                singular = (n % 2 == 0) != minus
                for split, play in (
                    [(0, False)] + [(k, False) for k in range(1, n)] + [(n // 2, True)]
                ):
                    r, rep = test(n, minus, split, play)
                    assert r["verdict"] == (
                        "refuted" if play and singular else "established"
                    ), r["summary"]
                    assert rep and len(rep) == (1 if split else n * (n - 1) // 2)
                    assert all(a["verified"] for a in rep)
                    nonzero = [a for a in rep if a["tor1_nonzero"]]
                    assert bool(nonzero) == (singular and split > 0 and not play)
                    row = [
                        n,
                        int(minus),
                        split,
                        int(play),
                        r["verdict"],
                        len(rep),
                        len(nonzero),
                        nonzero[0]["tor1_witness_polys"][0] if nonzero else "",
                    ]
                    w.writerow(row)
                    print(row, flush=True)
    study.compare(root / "report.csv", "mixers.csv")
