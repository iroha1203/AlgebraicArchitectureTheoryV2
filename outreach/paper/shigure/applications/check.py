"""付録の有限計算。標準ライブラリのみ。--archsig を指定すると電光板を再求解する。"""
import argparse
import json
import shutil
import subprocess
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory

from panel.panel import initial, press


def solve_panel(executable):
    with TemporaryDirectory() as tmp:
        work = Path(tmp) / "panel"
        shutil.copytree(Path(__file__).with_name("panel"), work,
                        ignore=shutil.ignore_patterns(".archsig", "archsig.lock", "__pycache__"))
        for args in [["lock"], ["solve", "--snapshot", "blank", "--change", "Lights.play",
                                "--max-candidates", "8"]]:
            data = json.loads(subprocess.check_output([executable, *args], cwd=work))
            assert data["semantics"] == "archsig/0.6.0" and data["verdict"] == "established"
        assert data["proof_scope"]["source_freshness"] == "fresh"
        solutions = set()
        for item in data["candidates"]:
            payload = item["payload"]
            assert payload["reevaluation_verified"]
            params = payload["param_assignments"]
            bits = [params[f"p{i}"] for i in range(25)]
            assert set(bits) <= {"0 mod 2", "1 mod 2"}
            solutions.add(sum(1 << i for i, v in enumerate(bits) if v == "1 mod 2"))
        assert len(solutions) == len(data["candidates"])
        return solutions


def check_panel(executable):
    # 第1行以外のボタンは、直上のランプを消す条件から順に決まる。
    solutions = set()
    for first in range(32):
        board, keys = initial(), first
        for i in range(25):
            if i >= 5 and board & (1 << (i - 5)):
                keys |= 1 << i
            if keys & (1 << i):
                board = press(board, i)
        if board == 0:
            solutions.add(keys)
    a = 0b10101_10101_00000_10101_10101
    b = 0b11011_00000_11011_00000_11011
    assert solutions == {0, a, b, a ^ b}

    def read(state):
        return tuple((state & mask).bit_count() % 2 for mask in (a, b))

    assert all(read(press(0, i)) == (0, 0) for i in range(25))
    assert len({read(1 << i) for i in range(25)}) == 4
    if executable:
        assert solve_panel(executable) == solutions
    print("panel", sorted(solutions), "CLI matched" if executable else "CLI not run")


def check_rhythm():
    def count(x, *lags):
        return sum(all(x[(i + d) % 8] for d in lags) for i in range(8))

    def pairs(x):
        return tuple(count(x, 0, d) for d in range(8))

    x = tuple(map(int, "11100100"))
    hits = {y for y in product((0, 1), repeat=8) if not count(y, 0, 1, 2) and pairs(y) == pairs(x)}
    inverse = tuple(1 - v for v in x)
    assert hits == {inverse[i:] + inverse[:i] for i in range(8)}
    counts = [len(hits)]
    for d, expected in [(4, 1), (3, 0)]:
        assert count(x, 0, 1, d) == expected
        assert all(count(y, 0, 1, d) == 1 for y in hits)
        counts.append(sum(count(y, 0, 1, d) == expected for y in hits))
    assert counts == [8, 8, 0]
    print("rhythm", counts)


def check_tuning():
    # 各根音から共通音までの比を同じオクターブにそろえ、隣接する根音の比を導く。
    chords = {"C": "CEG", "Dm": "DFA", "Em": "EGB", "F": "FAC", "G": "GBD", "Am": "ACE"}
    notes = {}
    for name, tones in chords.items():
        intervals = (Q(1), Q(6, 5) if name.endswith("m") else Q(5, 4), Q(3, 2))
        degrees = ["CDEFGAB".index(t) for t in tones]
        notes[name] = {n: r / 2 if n < degrees[0] else r for n, r in zip(degrees, intervals)}
    ratios = {}
    for a, b in combinations(chords, 2):
        common = notes[a].keys() & notes[b].keys()
        if common:
            r, = {notes[a][n] / notes[b][n] for n in common}
            ratios[a, b], ratios[b, a] = r, 1 / r

    def ratio(path):
        return prod(ratios[e] for e in zip(path, path[1:]))

    start = ("C", "F", "Dm", "G", "C")
    assert ratio(start) == Q(80, 81)
    assert ratio(("C", "Am", "Dm", "G", "C")) == Q(80, 81)
    choices = []
    for length in range(1, 6):
        for middle in product(chords, repeat=length - 1):
            song = start + middle + ("C",)
            # 曲を繰り返したとき、最後の C の次は前半の F に進む。
            if (all(e in ratios for e in zip(song, song[1:]))
                    and all(a != b for a, b in zip(song, song[2:] + ("F",)))):
                choices.append(song)
    returning = [s for s in choices if ratio(s) == 1]
    assert len(choices) == 19 and returning == [start + ("Em", "G", "Dm", "Am", "C")]
    print("continuation", len(choices), returning)

    def consistent(edges):
        roots = {}
        for source in chords:
            if source in roots:
                continue
            roots[source] = Q(1)
            todo = [source]
            while todo:
                a = todo.pop()
                for b in chords:
                    if (a, b) not in edges and (b, a) not in edges:
                        continue
                    value = roots[a] * ratios[a, b]
                    if b in roots and roots[b] != value:
                        return False
                    if b not in roots:
                        roots[b] = value
                        todo.append(b)
        return True

    for extra in [(), ("F",), ("Em",), ("F", "Em")]:
        edges = {e for e in combinations(("C", "Am", "Dm", "G") + extra, 2) if e in ratios}
        assert not consistent(edges)
        cuts = sorted(e for e in edges if consistent(edges - {e}))
        expected = {("Dm", "G")}
        if "F" not in extra:
            expected.add(("Am", "Dm"))
        if "Em" not in extra:
            expected.add(("C", "G"))
        if not extra:
            expected.add(("C", "Am"))
        assert set(cuts) == expected
        print("exception", extra, cuts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archsig", type=Path, help="ArchSig v0.6.0 実行ファイルのパス")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assert による検算のため Python の最適化を無効にしてください")
    check_panel(args.archsig.resolve() if args.archsig else None)
    check_rhythm()
    check_tuning()
