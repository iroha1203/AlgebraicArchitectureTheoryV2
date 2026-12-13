import csv
import itertools
from fractions import Fraction as F
from itertools import permutations


def hinge(study, root):
    exact = ["--target", "Rod.left_len", "--target", "Rod.right_len"]
    order2 = ["--target", "Rod.left2", "--target", "Rod.right2"]
    order1 = [*exact, "--future-req", "Rod.rise", "--req-dir", "t=1"]
    for name, change, args in [
        ("free", "fixed", order1),
        ("locked", "fixed", [*order1, "--target", "Rod.pinned"]),
        ("stuck", "fixed2", order2),
        ("sliding", "slide2", order2),
        ("reject", "raise", exact),
        ("finite", "glide", exact),
        ("forward", "moved_pin", exact),
        ("rail", "rail", exact),
        (
            "chosen",
            "glide",
            [
                *exact,
                "--why-not",
                "toy.x=-1/5",
                "--why-not",
                "toy.y=3/5",
                "--why-not",
                "toy.d=-2/5",
            ],
        ),
    ]:
        res = study.call(
            root,
            name,
            "solve",
            "--snapshot",
            "flat",
            "--change",
            "Rod." + change,
            *args,
            "--timeout",
            "10s",
            "--full-evidence",
            "--no-cache",
        )
        expected = "refuted" if name in {"locked", "stuck", "reject"} else "established"
        assert res["verdict"] == expected and res["exit_code"] == int(
            expected == "refuted"
        ), name
        cert = res["evidence"]["certificates"]
        if name in {"free", "locked"}:
            cand = cert["future_req"]["candidates"][0]
            req = cand["requirement_lifts"][0]
            assert req["liftable"] == (name == "free") and req["verified"]
            if name == "free":
                assert (
                    req["solution_u"] == ["0", "1"] and not cand["smooth_chart_exists"]
                )
        if name in {"stuck", "reject"}:
            assert cert["empty_witness"]["verified"]
        if name == "sliding":
            assert res["candidates"][0]["label"] == "u=-1/2, w=-1"
        if name in {"rail", "forward", "finite"}:
            candidate = res["candidates"][0]["payload"]
            assert candidate["reevaluation_verified"]
            assignment = {k: F(v) for k, v in candidate["param_assignments"].items()}
            x, y, d = (assignment[k] for k in "uvw")
            assert y == F(3, 5)
            assert (x + 1) ** 2 + y * y == 1 == (x - 1 - d) ** 2 + y * y
            if name == "rail":
                r = assignment["r"]
                assert d == -2 * r * r / (1 + r * r)
                assert x == F(-1, 5) and d == F(-2, 5)
        if name == "chosen":
            assert res["proof_scope"]["reevaluation_verified"]


def twins(study, root):
    def call(folder, label, *args):
        return study.call(
            folder,
            label,
            "solve",
            *args,
            "--timeout",
            "10s",
            "--full-evidence",
            "--no-cache",
        )

    def emit(rows):
        doc = [
            "archmap Sample using Twin {",
            '  origin o specification via human_adopted note "synthetic input";',
        ]
        for i, (x, y, a, b) in enumerate(rows):
            n = i + 1
            doc.extend(
                [
                    f"  snapshot s{i} by o {{",
                    f'    subject toy: Star @ "model.csv:{n}-{n}" {{ x={x}/1; y={y}/1; a={a}/1; b={b}/1; }}',
                    "  }",
                ]
            )
        (root / "model.csv").write_text(
            "".join(",".join(map(str, r)) + "\n" for r in rows)
        )
        (root / "star.archmap").write_text("\n".join(doc + ["}"]) + "\n")

    def image(z):
        x, y = z
        return x * x - y * y, 2 * x * y

    def dot(z, w):
        return sum(a * b for a, b in zip(z, w))

    def neg(z):
        return tuple(-a for a in z)

    pics = [(25, 0), (-7, 24), (-25, 0), (7, -24)]
    track = [(5, 0), (3, 4), (0, 5), (-4, 3), (-5, 0), (-3, -4), (0, -5), (4, -3)]
    inverse_points = [z for v in track[:4] for z in (v, neg(v))]
    emit([(0, 0, *p) for p in pics] + [(*z, *image(z)) for z in inverse_points])
    roots = []
    for i, p in enumerate(pics):
        res = call(
            root,
            "inverse" + str(i),
            "--snapshot",
            f"s{i}",
            "--change",
            "Mirror.spin",
            "--target",
            "Mirror.horizontal",
            "--target",
            "Mirror.vertical",
        )
        assert res["verdict"] == "established"
        data = res["candidates"][0]["payload"]
        ans = data["param_assignments"]
        z = tuple(F(ans[k]) for k in "uv")
        assert image(z) == p and data["reevaluation_verified"]
        assert {z, neg(z)} == {
            v for v in itertools.product(range(-5, 6), repeat=2) if image(v) == p
        }
        roots.append(tuple(map(int, z)))
    print("one inverse per frame", roots)

    for i, z in enumerate(inverse_points, 4):
        res = call(
            root,
            "tangent" + str(i),
            "--snapshot",
            f"s{i}",
            "--change",
            "Mirror.spin",
            "--target",
            "Mirror.turn",
            "--future-req",
            "Mirror.turn",
            "--req-dir",
            "t=1",
        )
        cand = res["evidence"]["certificates"]["future_req"]["candidates"][0]
        lift = cand["requirement_lifts"][0]
        assert (
            cand["smooth_chart_exists"]
            and cand["coker_jz_dim"] == 0
            and cand["torsor_dim"] == 0
        )
        assert (
            lift["verified"]
            and lift["liftable"]
            and list(map(F, lift["solution_u"])) == [F(-z[1], 2), F(z[0], 2)]
        )
        assert cand["nonzero_minors"][0]["determinant"] == "100"
    print("8 local steps, determinant 100, unique lifts")

    def solve(name, route, closed, skip=None, flip=False):
        folder = root / name
        folder.mkdir(exist_ok=True)
        n = len(route)
        coords = [roots[i] for i in route]
        if flip:
            coords = [neg(z) if i in (1, 3) else z for i, z in enumerate(coords)]
        put = lambda k, s: (folder / k).write_text(s + "\n")
        put(
            "archsig.workspace",
            'workspace Motion { root "."; schemas ["path.atoms"]; laws ["path.law"]; maps ["path.archmap"]; }',
        )
        put(
            "path.atoms",
            'schema Stage version 1 { data Sign "Choice of dancer" { Plus "first"; Minus "second"; } entity Movie "frames" {\n'
            + "".join(
                f'  x{i}: Z "x"; y{i}: Z "y"; s{i}: Sign "choice";\n' for i in range(n)
            )
            + "} }",
        )
        put("frames.csv", ",".join(f"{x},{y},Plus" for x, y in coords))
        put(
            "path.archmap",
            'archmap Clip using Stage { origin o specification via human_adopted note "synthetic input"; snapshot start by o { subject seq: Movie @ "frames.csv:1-1" {\n'
            + "".join(
                f"  x{i} = {x}; y{i} = {y}; s{i} = Sign.Plus;\n"
                for i, (x, y) in enumerate(coords)
            )
            + "} } }",
        )
        rules = [
            "law Dance using Stage {",
            "  invariant required first(p: Movie) { p.s0 == Sign.Plus }",
        ]

        def xy(k, i):
            return f"(if p.s{i} == Sign.Plus then p.{k}{i} else (0 - p.{k}{i}))"

        for i in range(1, n):
            if i == skip:
                continue
            expr = " + ".join(f"{xy(k, i - 1)} * {xy(k, i)}" for k in "xy")
            rules.append(f"  invariant required near{i}(p: Movie) {{ {expr} > 0 }}")
        if closed:
            rules.append(
                f"  invariant required back(p: Movie) {{ p.s0 == p.s{n - 1} }}"
            )
        free = range(1, n - int(closed))
        change = (
            "  change cast(p: Movie, "
            + ", ".join(f"v{i}: Sign" for i in free)
            + ") {\n"
            + "".join(f"    allow p.s{i} = v{i} cost 1;\n" for i in free)
            + "  }"
        )
        put("path.law", "\n".join(rules + [change, "}"]))
        res = call(
            folder,
            "result",
            "--snapshot",
            "start",
            "--change",
            "Dance.cast",
            "--max-candidates",
            "64",
        )
        got = set()
        for c in res["candidates"]:
            assert c["payload"]["reevaluation_verified"]
            choices = {
                v["field"]: int(v["value"]["path"].endswith("Minus"))
                for v in c["payload"]["assignments"]
            }
            got.add(
                tuple(
                    neg(v) if choices.get(f"s{i}", 0) else v
                    for i, v in enumerate(coords)
                )
            )
        possibilities = set()
        for path in itertools.product(*[(v, neg(v)) for v in coords]):
            if path[0] != coords[0] or (closed and path[-1] != path[0]):
                continue
            if all(i == skip or dot(path[i - 1], path[i]) > 0 for i in range(1, n)):
                possibilities.add(path)
        assert got == possibilities and (res["verdict"] == "established") == bool(
            possibilities
        )
        print(name, len(got), list(got))
        return got

    lap = [0, 1, 2, 3, 0]
    (trail,) = solve("open", lap, False)
    assert trail[0] == neg(trail[-1])
    assert not solve("closed", lap, True)
    assert len(solve("twice", lap + lap[1:], True)) == 1
    assert len(solve("retrace", [0, 1, 2, 1, 0], True)) == 1
    assert not solve("relabel", lap, True, flip=True)
    for j in range(1, 5):
        assert len(solve("cut" + str(j), lap, True, j)) == 1
    # Same start, finish, duration, and frame histogram, different closing behaviour.
    wind = [0, 1, 2, 3, 0, 1, 0]
    back = [0, 1, 2, 1, 0, 3, 0]
    assert sorted(wind) == sorted(back)
    assert not solve("same_hist_wind", wind, True)
    assert len(solve("same_hist_back", back, True)) == 1
    folder = root / "memory"
    folder.mkdir(exist_ok=True)
    (folder / "archsig.workspace").write_text(
        'workspace Memory { root "."; schemas ["m.atoms"]; laws ["m.law"]; maps ["m.archmap"]; }\n'
    )
    # Direct forward simulation: at a given stage, turn by +1 or -1 on an 8-point track.
    assert [image(v) for v in track] == pics * 2
    rows = []
    paths = []
    for steps in itertools.product((-1, 1), repeat=6):
        off = 0
        indexes = [off]
        for s in steps:
            off = (off + s) % 8
            indexes.append(off)
        observed = [pics.index(image(track[k])) for k in indexes]
        if observed[-1] != 0:
            continue
        paths.append("".join("ABCD"[i] for i in observed))
        cuts = sum({a, b} == {0, 3} for a, b in itertools.pairwise(observed))
        h = tuple(observed.count(a) for a in range(4))
        rows.append((*h, cuts, *track[indexes[0]], *track[indexes[-1]]))
    assert len(rows) == 32
    fields = ["h0", "h1", "h2", "h3", "cuts", "x0", "y0", "x6", "y6"]
    (folder / "m.atoms").write_text(
        'schema Camera version 1 { entity Film "seven frames" {\n'
        + "".join(f'  {k}: Z "{k}";\n' for k in fields)
        + "} }\n"
    )
    (folder / "m.law").write_text("""law Track using Camera {
      invariant required back(p: Film) { p.x0 == p.x6 and p.y0 == p.y6 }
      expose album(p: Film) { reads p.h0, p.h1, p.h2, p.h3; }
      expose bit(p: Film) { reads rem(p.cuts, 2); }
    }
    """)
    (folder / "films.csv").write_text(
        "".join(",".join(map(str, r)) + "\n" for r in rows)
    )
    doc = [
        'archmap Movies using Camera { origin o specification via human_adopted note "synthetic input"; snapshot takes by o {'
    ]
    for i, r in enumerate(rows, 1):
        body = " ".join(f"{k} = {v};" for k, v in zip(fields, r))
        doc.append(f'  subject take{i}: Film @ "films.csv:{i}-{i}" {{ {body} }}')
    (folder / "m.archmap").write_text("\n".join(doc + ["} }"]) + "\n")
    for obs in ("album", "bit"):
        res = study.call(
            folder,
            obs,
            "plan-obs",
            "--check-fibers",
            "--snapshot",
            "takes",
            "--target",
            "Track.back",
            "--expose",
            "Track." + obs,
            "--full-evidence",
            "--no-cache",
        )
        groups = {}
        for r in rows:
            groups.setdefault(r[:4] if obs == "album" else r[4] % 2, set()).add(
                r[5:7] == r[7:]
            )
        split = sum(len(v) > 1 for v in groups.values())
        print(obs, res["verdict"], len(groups), split)
        assert res["verdict"] == ("established" if obs == "bit" else "refuted")
        assert bool(split) == (obs == "album")

        assert (len(groups), split) == ((12, 4) if obs == "album" else (2, 0))
    with (root / "paths.csv").open("w") as out:
        writer = csv.writer(out)
        writer.writerow(
            ["path", "A", "B", "C", "D", "crossings_AD", "x0", "y0", "x6", "y6"]
        )
        for path, row in zip(paths, rows):
            writer.writerow([path, *row])
    study.compare(root / "paths.csv", "paths.csv")


def carousel(study, root):
    def check(n, p):
        m = len(p)
        folder = root / ("carousel" + str(n) + "_" + "".join(map(str, p)))
        folder.mkdir(exist_ok=True)
        (folder / "archsig.workspace").write_text(
            'workspace Magic { root "."; schemas ["wheel.atoms"]; laws ["wheel.law"]; maps ["wheel.archmap"]; }\n'
        )
        (folder / "wheel.atoms").write_text(
            'schema Wheel version 1 { entity Doll "Doll" { station: Text "station"; mask: Z "hidden mask"; } }\n'
        )
        (folder / "source.csv").write_text(
            "".join("s0," + str(i) + "\n" for i in range(m))
        )
        (folder / "wheel.archmap").write_text(
            'archmap Cast using Wheel { origin t specification via human_adopted note "synthetic input"; snapshot start by t {\n'
            + "".join(
                f'  subject d{i}: Doll @ "source.csv:{i + 1}-{i + 1}" {{ station = "s0"; mask = {i}; }}\n'
                for i in range(m)
            )
            + "} }\n"
        )
        s = ["law Spin using Wheel {"]
        for i in range(n):
            s.append(f'  operation go{i}(d: Doll) when d.station == "s{i}" {{')
            s.append(f'    d.station\' = "s{(i + 1) % n}";')
            if i == n - 1:
                expr = str(p[-1])
                for k in reversed(range(m - 1)):
                    expr = f"(if d.mask == {k} then {p[k]} else {expr})"
                s.append(f"    d.mask' = {expr};")
            s.append("  }")
        s.extend(
            [
                "  correspondence next(a: Doll -> b: Doll) {",
                "    map a.station -> b.station;",
                "    map a.mask -> b.mask;",
                "    symmetry turn {",
            ]
        )
        for i in range(n):
            s.append(f"      s{i} -> s{(i + 1) % n}; go{i} -> go{(i + 1) % n};")
        s.extend(["    }", "  }", "}"])
        (folder / "wheel.law").write_text("\n".join(s) + "\n")
        cmd = [
            "compose",
            "--merge",
            "--correspondence",
            "Spin.next",
            "--snapshot",
            "start",
            "--no-cache",
            "--full-evidence",
            "--limit",
            "max_enum_points=512",
            "--limit",
            "max_nonabelian_group_search=1500000",
        ]
        j = study.call(folder, "output", *cmd)

        def power(f, k):
            a = tuple(range(m))
            for _ in range(k):
                a = tuple(f[x] for x in a)
            return a

        roots = [r for r in permutations(range(m)) if power(r, n) == tuple(p)]
        report = j["evidence"]["certificates"].get("holonomy_h2", {})
        print(
            n, p, len(roots), roots[:1], j.get("verdict"), j.get("summary"), flush=True
        )
        assert j["verdict"] == ("established" if roots else "refuted") and j[
            "exit_code"
        ] == (not roots)
        assert (
            report["verified"]
            and report["all_elements_liftable"]
            and report["visible_group_order"] == n
        )
        assert report["status"] == ("split_exists" if roots else "h2_obstruction")
        # Verify a full correction on all stations and hidden labels.
        if roots:

            def step(pair):
                station, mask = pair
                return ((station + 1) % n, p[mask] if station == n - 1 else mask)

            def turn(pair):
                station, mask = step(pair)
                return (station, roots[0].index(mask))

            for station in range(n):
                for mask in range(m):
                    orig = (station, mask)
                    assert turn(step(orig)) == step(turn(orig))
                    after = orig
                    for _ in range(n):
                        after = turn(after)
                    assert after == orig
        return [
            n,
            "".join(map(str, p)),
            len(roots),
            report["status"],
            report["vertical_group_order"],
            report["cocycle_method"],
        ]

    with (root / "summary.csv").open("w") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(
            [
                "stations",
                "permutation",
                "root_count",
                "result",
                "vertical_group_order",
                "method",
            ]
        )
        for n in range(2, 9):
            for p in (
                (1, 0),
                (1, 2, 0),
                (1, 0, 2),
                (1, 0, 3, 2),
                (1, 2, 3, 0),
                (1, 0, 3, 2, 5, 4),
                (1, 0, 3, 2, 5, 4, 7, 6),
            ):
                out.writerow(check(n, p))
    study.compare(root / "summary.csv", "carousel.csv")
