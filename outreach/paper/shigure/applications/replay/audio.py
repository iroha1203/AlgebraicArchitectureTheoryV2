"""Render a signed mix designed by ArchSig at exact integer PCM resolution."""

import json
import random
import struct
import wave
from fractions import Fraction as F
from math import exp, pi, sin


def render(here):
    gains = json.loads((here / "gains.json").read_text())
    rate = 24000
    beat = rate // 4
    N = beat * 12
    rng = random.Random(247)
    tau = 2 * pi

    def synth(i):
        k, j = divmod(i, beat)
        t = j / rate
        u = (i % (beat * 3)) / rate
        v = (i % (beat * 2)) / rate

        # Near the beginning of each note, attack and release both stay finite.
        def env(s, d, c):
            return min(1, s * 125) * min(1, (d - s) * 125) * exp(-c * s)

        f, g, h = (
            [523, 659, 784, 0, 1047, 784, 659, 0, 988, 784, 587, 659][k],
            [131, 110, 98, 147][k // 3],
            [440, 554, 494, 880, 831, 554][k // 2],
        )
        bell = env(t, 0.25, 10) * (
            sin(tau * f * t)
            + 0.38 * sin(tau * f * 2.01 * t)
            + 0.16 * sin(tau * f * 3.82 * t)
        )
        bass = env(u, 0.75, 2.3) * (
            sin(tau * g * u) + 0.35 * sin(tau * g * 2 * u) + 0.2 * sin(tau * g * 3 * u)
        )
        flute = env(v, 0.5, 0.9) * (
            sin(tau * h * v + 0.13 * sin(tau * 5 * v)) + 0.15 * sin(tau * 2 * h * v)
        )
        beats = env(t, 0.25, 23) * (
            (sin(tau * 70 * t + 6 * (1 - exp(-52 * t))) if k % 3 == 0 else 0.0)
            + rng.uniform(-1, 1) * (0.65 if k % 3 == 2 else 0.2)
        )
        return tuple(2 * round(x * 3500) for x in [bell, bass, flute, beats])

    songs = [list(row) for row in zip(*(synth(i) for i in range(N)))]

    def wav(name, samples):
        assert max(abs(v) for v in samples) < 32767
        with wave.open(str(here / (name + ".wav")), "wb") as out:
            out.setparams((1, 2, rate, 0, "NONE", "not compressed"))
            out.writeframes(struct.pack(f"<{len(samples)}h", *samples))
        with wave.open(str(here / (name + ".wav")), "rb") as inp:
            return list(
                struct.unpack(f"<{len(samples)}h", inp.readframes(inp.getnframes()))
            )

    def build(signs):
        n = len(signs)
        rows = gains[signs]
        assert all(abs(F(q)) == F(1, 2) for row in rows for q in row)
        wires = []
        for j in range(n):
            signs2 = [int(F(row[j]) * 2) for row in rows]
            signal = [
                sum(s * y for s, y in zip(signs2, frame)) // 2
                for frame in zip(*songs[:n])
            ]
            wires.append(wav(str(n) + chr(65 + j), signal))

        def mix(i, s):
            return [a + s * b for a, b in zip(wires[i], wires[(i + 1) % n])]

        buses = [mix(i, 1 if signs[i] == "+" else -1) for i in range(n)]
        assert buses == songs[:n]
        demo = []
        for track in (
            [wires[0], *buses] if n == 3 else [*buses[:3], mix(3, 1), buses[3]]
        ):
            demo.extend(track + [0] * (rate // 4))
        assert wav("demo" + str(n), demo) == demo
        print(
            "input/output samples match after reading back",
            n * N,
            "max=",
            max(map(abs, demo)),
        )
        if n == 4:
            assert mix(3, 1) == [a - b + c for a, b, c in zip(*songs[:3])]
            assert mix(3, 1) != songs[3]

    build("+++")
    build("+++-")
