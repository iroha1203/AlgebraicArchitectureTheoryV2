import csv
import itertools
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product


def cards(study, D):
    V = range(1, 6)
    E = tuple("".join(map(str, e)) for e in combinations(V, 2))
    X = list(product((0, 1), repeat=5))

    def flips(x):
        return tuple(int(a != int(sum(x) > 2)) for a in x)

    def replies(x, g):
        return tuple(x[int(i) - 1] ^ x[int(j) - 1] for i, j in g)

    def all_rows(g):
        for x in X:
            ans = replies(x, g)
            for lie in range(-1, len(g)):
                yield x, tuple(y ^ (j == lie) for j, y in enumerate(ans))

    def analyse(g):
        fibers = defaultdict(set)
        for x, q in all_rows(g):
            fibers[q].add(x)
        tests = [
            lambda x: sum(x) in (0, 5),
            lambda x: sum(flips(x)),
            flips,
            lambda x: x[0],
        ]
        split = tuple(
            sum(len({f(x) for x in block}) > 1 for block in fibers.values())
            for f in tests
        )
        return len(fibers), split

    def graph_search():
        counts = Counter()
        for n in range(11):
            for g in combinations(E, n):
                f, (u, k, m, first) = analyse(g)
                assert (u == 0) == (k == 0) == (m == 0)
                assert first == f
                if m == 0:
                    counts[n] += 1
        print("all 1024 graphs: sufficient cases by edge count", dict(counts))
        assert counts == {8: 15, 9: 10, 10: 1}

    def generate(name, g):
        directory = D / name
        directory.mkdir(exist_ok=True)
        (directory / "archsig.workspace").write_text(
            'workspace Cards { root "."; schemas ["c.atoms"]; laws ["c.law"]; maps ["c.archmap"]; }\n'
        )
        fields = ["x" + str(i) for i in V] + ["p" + e for e in g]
        (directory / "c.atoms").write_text(
            'schema Evidence version 1 { entity Row "Five cards" {\n'
            + "".join(f'  {f}: Z "{f}";\n' for f in fields)
            + "} }\n"
        )
        sums = " + ".join(f"x.x{i}" for i in V)
        tests = {"uniform": f"{sums} == 0 or {sums} == 5", "face": "x.x1 == 1"}
        for i in V:
            tests["flip" + str(i)] = (
                f"(x.x{i} == 1 and {sums} <= 2) or (x.x{i} == 0 and {sums} >= 3)"
            )
        reads = ", ".join(f"x.p{e}" for e in g)
        (directory / "c.law").write_text(
            f"law Trick using Evidence {{\n  expose answers(x: Row) {{ reads {reads}; }}\n"
            + "".join(
                f"  invariant required {k}(x: Row) {{ {f} }}\n"
                for k, f in tests.items()
            )
            + "}\n"
        )
        doc = [
            "archmap Cards using Evidence {",
            '  origin t specification via human_adopted note "synthetic input";',
            "  snapshot allRows by t {",
        ]
        with (directory / "enumerated.csv").open("w") as out:
            w = csv.writer(out, lineterminator="\n")
            w.writerow(fields)
            for j, (x, r) in enumerate(all_rows(g), 2):
                w.writerow(x + r)
                body = " ".join(f"{key} = {val};" for key, val in zip(fields, x + r))
                doc.append(
                    f'    subject sample{j}: Row @ "enumerated.csv:{j}-{j}" {{ {body} }}'
                )
        (directory / "c.archmap").write_text("\n".join(doc + ["  }", "}"]) + "\n")
        print(name, g, j - 1, analyse(g), flush=True)

        assert study.call(directory, "lock", "lock")["verdict"] == "established"
        for k in tests:
            r = study.call(
                directory,
                k,
                "plan-obs",
                "--check-fibers",
                "--locked",
                "--no-cache",
                "--snapshot",
                "allRows",
                "--expose",
                "Trick.answers",
                "--target",
                "Trick." + k,
            )
            assert (r["verdict"] == "established") == (k != "face")

    graph_search()
    g = [e for e in E if e not in {"12", "34"}]
    assert analyse(g) == (144, (0, 0, 0, 144))
    generate("wheel", g)


def dials(study, here):
    def put(name, body):
        (here / name).write_text(body + "\n")

    put(
        "archsig.workspace",
        'workspace Dials { root "."; schemas ["dial.atoms"]; laws ["dial.law"]; maps ["dial.archmap"]; }',
    )
    put(
        "dial.atoms",
        'schema Dials version 1 { entity Buttons "steps" { a: Z "A"; b: Z "B"; } }',
    )
    states = list(itertools.product(range(3), repeat=2))
    put("steps.csv", "\n".join(f"{a},{b}" for a, b in states))
    put(
        "dial.archmap",
        'archmap Codes using Dials { origin t specification via human_adopted note "synthetic input"; snapshot cases by t {\n'
        + "\n".join(
            f'subject s{i}: Buttons @ "steps.csv:{i}-{i}" {{ a = {a}; b = {b}; }}'
            for i, (a, b) in enumerate(states, 1)
        )
        + "\n} }",
    )
    with (here / "counts.csv").open("w") as out:
        w = csv.writer(out, lineterminator="\n")
        w.writerow(["ticks", "A", "B", "detection", "count", "where", "edit"])
        for m in range(4, 10):
            pairs = list(itertools.product(range(m), repeat=2))
            totals = [0] * 4
            for offset in range(0, len(pairs), 10):
                folder = here / f"batch{m}_{offset}"
                folder.mkdir()
                for file in [
                    "archsig.workspace",
                    "dial.atoms",
                    "dial.archmap",
                    "steps.csv",
                ]:
                    (folder / file).write_bytes((here / file).read_bytes())
                batch = pairs[offset : offset + 10]
                (folder / "dial.law").write_text(
                    """law Clock using Dials {
    invariant required bothOK(x: Buttons) { x.a == 1 and x.b == 1 }
    invariant required bothBad(x: Buttons) { x.a != 1 and x.b != 1 }
    """
                    + "\n".join(
                        f"expose p{i}q{j}(x: Buttons) {{ reads rem({i} * x.a + {j} * x.b, {m}); }}"
                        for i, j in batch
                    )
                    + "\n}"
                )
                assert (
                    study.call(folder, f"lock{m}_{offset}", "lock")["verdict"]
                    == "established"
                )
                for i, j in batch:
                    split = [set() for _ in range(m)]
                    for a, b in states:
                        bad = (a != 1, b != 1)
                        split[(i * a + j * b) % m].add(
                            (any(bad), sum(bad), bad, (a, b))
                        )
                    ok = [
                        int(all(len({x[k] for x in group}) <= 1 for group in split))
                        for k in range(4)
                    ]
                    assert (
                        study.call(
                            folder,
                            f"dial{m}_{i}_{j}",
                            "plan-obs",
                            "--locked",
                            "--no-cache",
                            "--check-fibers",
                            "--snapshot",
                            "cases",
                            "--expose",
                            f"Clock.p{i}q{j}",
                            "--target",
                            "Clock.bothOK",
                            "--target",
                            "Clock.bothBad",
                        )["verdict"]
                        == "established"
                    ) == ok[1], (m, i, j, ok)
                    w.writerow([m, i, j, *ok])
                    totals = [x + y for x, y in zip(totals, ok)]
            print(m, len(pairs), totals, flush=True)
            assert (
                totals[1:]
                == {
                    4: [0, 0, 0],
                    5: [0, 0, 0],
                    6: [8, 8, 0],
                    7: [0, 0, 0],
                    8: [16, 16, 0],
                    9: [24, 24, 24],
                }[m]
            )


def clocks(study, here):
    def table(n, m):
        X = list(itertools.product(range(3), repeat=n))
        return {
            w: tuple(sum(a * b for a, b in zip(w, x)) % m for x in X)
            for w in itertools.product(range(m), repeat=n)
        }

    def partitions(read):
        blocks = defaultdict(list)
        for i, val in enumerate(read):
            blocks[val].append(i)
        return blocks

    def passes(cell, t, goal):
        seen = {}
        for i in cell:
            if seen.setdefault(t[i], goal[i]) != goal[i]:
                return False
        return True

    def exhaustive():
        X = list(itertools.product(range(3), repeat=3))
        goals = [
            tuple(sum(y != 1 for y in x) for x in X),
            tuple(tuple(y != 1 for y in x) for x in X),
        ]
        weights = {m: table(3, m) for m in (3, 7)}
        with (here / "policies.csv").open("w") as out:
            wri = csv.writer(out, lineterminator="\n")
            wri.writerow(
                [
                    "first",
                    "second",
                    "goal",
                    "weights",
                    "fixed solutions",
                    "adaptive solutions per reachable readout (product)",
                    "defeating branch",
                ]
            )
            for m, q in [(7, 3), (3, 7)]:
                for name, goal in zip(["count", "positions"], goals):
                    N, A, F = 0, 0, 0
                    for w, r in weights[m].items():
                        cells = partitions(r)
                        choices = {
                            z: {v for v, t in weights[q].items() if passes(S, t, goal)}
                            for z, S in cells.items()
                        }
                        if (m, name, w) == (7, "count", (1, 2, 3)):
                            assert [len(choices[i]) for i in range(7)] == [2] * 6 + [18]
                        fixed = set.intersection(*choices.values())
                        num = 1
                        for opts in choices.values():
                            num *= len(opts)
                        ctr = next((z for z, opts in choices.items() if not opts), "")
                        wri.writerow([m, q, name, w, len(fixed), num, ctr])
                        N += bool(num)
                        A += num
                        F += len(fixed)
                    print(
                        m,
                        q,
                        name,
                        "usable first weights",
                        N,
                        "of",
                        m**3,
                        "adaptive policies",
                        A,
                        "fixed pairs",
                        F,
                    )
                    assert A == (55296 if m == 7 and name == "count" else 0)
                    assert N == (48 if m == 7 and name == "count" else 0) and F == 0

    def representative(n):
        root = here / f"n{n}"
        root.mkdir(exist_ok=True)
        X = list(itertools.product(range(3), repeat=n))
        cols = "abcd"[:n]
        s = [
            "archmap Clockwork using Dials {",
            'origin demo specification via human_adopted note "synthetic input";',
            "snapshot cases by demo {",
        ]
        with (root / "input.csv").open("w") as out:
            wri = csv.writer(out, lineterminator="\n")
            wri.writerow(list(cols))
            for i, x in enumerate(X, 2):
                wri.writerow(x)
                values = " ".join(f"{k} = {v};" for k, v in zip(cols, x))
                s.append(f'subject s{i}: Buttons @ "input.csv:{i}-{i}" {{ {values} }}')
        (root / "clock.archmap").write_text("\n".join(s + ["}", "}"]) + "\n")
        (root / "clock.atoms").write_text(
            'schema Dials version 1 { entity Buttons "button steps" {\n'
            + "".join(f'{k}: Z "steps {k}";\n' for k in cols)
            + "} }\n"
        )
        (root / "archsig.workspace").write_text(
            'workspace Analysis { root "."; schemas ["clock.atoms"]; laws ["clock.law"]; maps ["clock.archmap"]; }\n'
        )
        laws = ["law Trial using Dials {"]
        terms = " + ".join(f"(if x.{k} == 1 then 0 else 1)" for k in cols)
        spec = {
            "detection": {"allOK": f"{terms} == 0"},
            "count": {f"bad{i}": f"{terms} == {i}" for i in range(n)},
            "positions": {"ok" + k: f"x.{k} == 1" for k in cols},
            "edits": {f"step{k}is{i}": f"x.{k} == {i}" for k in cols for i in range(2)},
        }
        for test in spec.values():
            for label, p in test.items():
                laws.append(
                    "invariant required " + label + "(x: Buttons) { " + p + " }"
                )
        if n == 3:
            r = "rem(x.a + 2 * x.b + 3 * x.c, 7)"
            w = lambda z: (
                (1, 1, 0) if z in (1, 4) else (0, 1, 2) if z in (2, 3) else (1, 0, 2)
            )

            def plan(a, b, c):
                z = (a + 2 * b + 3 * c) % 7
                return (z, sum(t * v for t, v in zip((a, b, c), w(z))) % 3)

            views = {
                "adapt": (
                    f"{r}, rem((if {r} == 1 or {r} == 4 then x.a + x.b else (if {r} == 2 or {r} == 3 then x.b + 2 * x.c else x.a + 2 * x.c)), 3)",
                    plan,
                ),
                "fixed": (
                    f"{r}, rem(x.a + 2 * x.c, 3)",
                    lambda a, b, c: ((a + 2 * b + 3 * c) % 7, (a + 2 * c) % 3),
                ),
                "otherFixed": (
                    f"{r}, rem(x.a + x.b, 3)",
                    lambda a, b, c: ((a + 2 * b + 3 * c) % 7, (a + b) % 3),
                ),
                "thirdFixed": (
                    f"{r}, rem(x.b + 2 * x.c, 3)",
                    lambda a, b, c: ((a + 2 * b + 3 * c) % 7, (b + 2 * c) % 3),
                ),
            }
        else:
            s = "x.a + 3 * x.b + 9 * x.c + 27 * x.d"
            views = {
                "single": (
                    f"rem({s}, 36)",
                    lambda a, b, c, d: ((a + 3 * b + 9 * c + 27 * d) % 36,),
                ),
                "fourNine": (
                    f"rem({s}, 4), rem({s}, 9)",
                    lambda a, b, c, d: (
                        (a + 3 * b + 9 * c + 27 * d) % 4,
                        (a + 3 * b + 9 * c + 27 * d) % 9,
                    ),
                ),
                "twoEighteen": (
                    "rem(x.a, 2), rem(x.b + 3 * x.c + 9 * x.d, 18)",
                    lambda a, b, c, d: (a % 2, (b + 3 * c + 9 * d) % 18),
                ),
                "twoSix": (
                    "rem(x.a + 3 * x.b, 6), rem(x.c + 3 * x.d, 6)",
                    lambda a, b, c, d: ((a + 3 * b) % 6, (c + 3 * d) % 6),
                ),
            }
        for label, (read, _) in views.items():
            laws.append(f"expose {label}(x: Buttons) {{ reads {read}; }}")
        (root / "clock.law").write_text("\n".join(laws + ["}"]) + "\n")

        def run(title, *args):
            return study.call(root, title, *args)["verdict"] == "established"

        assert run("lock", "lock")
        for label, (_, read) in views.items():
            groups = partitions([read(*x) for x in X])
            goals = []
            for x in X:
                bad = tuple(v != 1 for v in x)
                goals.append((any(bad), sum(bad), bad, x))
            verdicts = []
            for j, (target, items) in enumerate(spec.items()):
                args = [a for s in items for a in ["--target", "Trial." + s]]
                passed = run(
                    label + "-" + target,
                    "plan-obs",
                    "--check-fibers",
                    "--no-cache",
                    "--locked",
                    "--snapshot",
                    "cases",
                    "--expose",
                    "Trial." + label,
                    *args,
                )
                split = sum(
                    len({goals[i][j] for i in ids}) > 1 for ids in groups.values()
                )
                verdicts.append(split)
                assert passed == (split == 0), (label, target, split, passed)
            print(
                "ArchSig+Python",
                n,
                label,
                len(groups),
                "observations, split (detection,count,positions,edits)",
                verdicts,
            )
            if label == "adapt":
                assert len(groups) == 21 and verdicts == [0, 0, 6, 6]
                with (root / "decoder.csv").open("w") as f:
                    wri = csv.writer(f, lineterminator="\n")
                    wri.writerow(["read7", "steps3", "read3", "count", "states"])
                    for (z, q), ids in sorted(groups.items()):
                        wri.writerow(
                            [
                                z,
                                w(z),
                                q,
                                goals[ids[0]][1],
                                " ".join("".join(map(str, X[i])) for i in ids),
                            ]
                        )

    exhaustive()
    representative(3)
    representative(4)
    study.compare(here / "n3" / "decoder.csv", "clock.csv")


def box(study, root):
    def words(n):
        return ["".join(w) for k in range(n + 1) for w in product("AB", repeat=k)]

    def read(w, openend=False, cloning=False):
        x, y, z = 1, 0, 0
        for c in w:
            if c == "A":
                x, y, z = y, x, 0 if openend else z
            else:
                y, z = z, y + z if cloning else y
        return x

    base = {w: read(w) for w in words(5)}

    def rank(M):
        basis = {}
        for row in M:
            r = list(map(Fraction, row))
            for i in range(len(r)):
                if not r[i]:
                    continue
                if i in basis:
                    r = [a - r[i] * b for a, b in zip(r, basis[i])]
                else:
                    basis[i] = [x / r[i] for x in r]
                    break
        return len(basis)

    def rank_lower_bound(H):
        return max(
            rank([[H[p + s] for s in words(j)] for p in words(i)])
            for i, j in [(2, 3), (3, 2)]
        )

    def evaluate(d, cert, word):
        assert cert["minimality"]["all_minimal"]
        cert = cert["synthesis"]
        assert cert["table_entries_checked"] == 63 and cert["reevaluation"]["matched"]
        assert cert["reconstructed_sorts"][0]["hankel_rank"] == 3
        assert cert["reconstructed_sorts"][0]["input_matrix"] == [["1"], ["0"], ["0"]]
        assert cert["reconstructed_sorts"][0]["output_matrix"] == [["1", "0", "0"]]
        matrices = {op["op"]: op["matrix"] for op in cert["reconstructed_ops"]}
        (d / "archsig.workspace").write_text(
            'workspace Single { root "."; schemas ["t.atoms"]; laws ["t.law"]; maps ["t.archmap"]; }\n'
        )
        (d / "t.atoms").write_text(
            'schema Single version 1 { entity Game "One box" {\n'
            + "".join(f'  x{i}: Q "coordinate";\n' for i in range(3))
            + "} }\n"
        )
        (d / "t.archmap").write_text(
            'archmap Sample using Single { origin o specification via human_adopted note "start coordinate from trace reconstruction"; snapshot start by o { subject test: Game { x0 = 1; x1 = 0; x2 = 0; } } }\n'
        )
        laws = [
            "law Box using Single {",
            "  invariant required lamp(p: Game) { p.x0 * p.x0 == p.x0 }",
        ]
        for op, mat in matrices.items():
            laws.append(f"  operation {op}(p: Game) {{")
            for i, row in enumerate(mat):
                rhs = (
                    " + ".join(f"{v} * p.x{j}" for j, v in enumerate(row) if v != "0")
                    or "0"
                )
                laws.append(f"    p.x{i}' = {rhs};")
            laws.append("  }")
        (d / "t.law").write_text("\n".join(laws + ["}"]) + "\n")

        result = study.call(
            d,
            "lamp",
            "verify",
            "--all-words",
            "--snapshot",
            "start",
            "--target",
            "Box.lamp",
            "--no-cache",
            "--full-evidence",
        )
        assert result["verdict"] == ("refuted" if word else "established")
        row = result["evidence"]["certificates"]["safe_scheme"][
            "initial_state_results"
        ][0]
        assert row["verified"] and row["safe_for_all_words"] == (not word)
        if word:
            assert row["counterexample_word"] == [
                "red" if c == "A" else "blue" for c in word
            ]
            assert row["reached_state"]["x0"] == "2"

    rank_counts = Counter()
    for w in words(5)[1:]:
        d = base.copy()
        d[w] ^= 1
        r = rank_lower_bound(d)
        rank_counts[r] += 1
        folder = root / w
        folder.mkdir()
        (folder / "archsig.workspace").write_text(
            'workspace Echo { root "."; schemas ["echo.atoms"]; laws ["echo.law"]; maps ["echo.archmap"]; }'
        )
        (folder / "echo.atoms").write_text(
            'schema Hall version 1 { entity Ball "Ball game" { light: Q "left sensor reading"; } }'
        )
        (folder / "echo.law").write_text("law HallOps using Hall {}")
        data = [
            "archmap Samples using Hall {",
            'origin o specification via human_adopted note "one simulated reading inverted";',
            "snapshot start by o { subject pulse: Ball { light = 1; } }",
            "trace fake on Ball observing Q by o {",
        ]
        for v, value in d.items():
            path = ", ".join("red" if c == "A" else "blue" for c in v)
            data.append(f"[{path}] => {value};")
        (folder / "echo.archmap").write_text("\n".join(data + ["}", "}"]))
        result = study.call(
            folder,
            "recover",
            "plan-obs",
            "--from-trace",
            "fake",
            "--max-state-dim",
            "3",
            "--check-minimality",
            "--full-evidence",
            "--no-cache",
        )
        assert result["verdict"] == ("refuted" if r > 3 else "established")
        if r <= 3:
            assert w in ("ABABA", "ABBBA")
            assert all(
                d[p + s] == int(i == j)
                for i, p in enumerate(("", "A", "AB"))
                for j, s in enumerate(("", "A", "BA"))
            )
            model = folder / "model"
            model.mkdir()
            evaluate(
                model,
                result["evidence"]["certificates"]["hankel_realization"],
                "ABBBBA" if w == "ABBBA" else "",
            )
    assert rank_counts == Counter({4: 31, 5: 18, 6: 11, 3: 2})
    assert [w for w in words(5) if read(w) != read(w, True)] == ["ABABA"]
    assert [w for w in words(5) if read(w) != read(w, cloning=True)] == ["ABBBA"]
    assert [
        (w, read(w, cloning=True)) for w in words(6) if read(w, cloning=True) > 1
    ] == [("ABBBBA", 2)]
