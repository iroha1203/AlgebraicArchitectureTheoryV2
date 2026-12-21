<!--
Writing notes (docs/outreach/guideline.md Section 1)
- Article type: Engineering / Practical article (ArchSig Advent Calendar 2026 — Day 12 Special: ArchSig Cup)
- Target audience: Software engineers who view formal methods or ArchSig as heavy verification-only tooling, and developers who enjoy mathematical puzzles, magic tricks, and music theory.
- Takeaways:
  1. The "ArchSig is an algebraic-geometry calculator" realization: because targets, rules, and observations are supplied via Atom definitions, Laws, and ArchMaps, the exact same unmodified ArchSig v0.6.0 binary solves magic tricks, drum rhythms, and just-intonation harmony.
  2. Through the winning entry ("The Un-erasable Suit"), see how a repair solution (button presses) turns into an observation method (invariant readout positions) via symmetry—bridging directly into Day 13's SHIGURE paper walkthrough.
  3. Across three musical entries, see how observation choice separates detection from full reconstruction, and how two independent agents discovered the exact same 80/81 syntonic comma drift and repaired it in two opposite ways.
  4. Clear separation between what ArchSig computed and what the contestants built around it, plus minimal inputs and reproducible verification commands.
-->

# [Special] ArchSig Cup: Yes, ArchSig Can Do Magic Tricks and Compose Music

*What happens when four independent AI agents get free rein with an unmodified ArchSig v0.6.0 binary? A 5×5 light-panel card trick, a drum beat played only on rests, and two independent discoveries of the 80/81 syntonic comma.*

> **ArchSig Advent Calendar 2026 — Day 12 (Special Event: ArchSig Cup)**
> Across 14 days (Dec 12–25), this series explores the architecture verification CLI **ArchSig v0.6.0**. After seven days of serious software engineering use cases, today is a playful special episode. It stands completely on its own.
> For an overview and documentation, see the [ArchSig website (iroha1203.dev/archsig)](https://iroha1203.dev/archsig/).

![A crystal mascot robot wearing a magician top hat surrounded by a glowing 5x5 light panel, four floating card suits, a circular drum rhythm ring, and golden harmonic waves](../assets/archsig_advent_day12_cover.png)

> Pick any playing card suit you like: **♠　♥　♣　♦**
>
> I will flip **just one** lamp on this 5×5 light panel.
> After that, you may press any buttons as many times as you want.
> Just by looking at the final board, I will tell you which suit you picked.

Let us start with that magic trick.

Over the past seven days (Days 5–11), we walked through serious software engineering workflows: upfront design search, implementation verification, test optimization, spec changes, multi-team merges, legacy systems, and TLA+ model checking. Today, we take a breather with a special event: the **ArchSig Cup**.

The premise was simple. We gave four independent AI agents an open prompt: *"Pick any topic you want and build something fun using the released **ArchSig v0.6.0**."*

The results surprised us. Three out of four agents chose **music** instead of software—and two of them, working completely independently, discovered the exact same **just-intonation pitch drift (`80/81`)** from two different angles. The fourth agent built the light-panel magic trick above, **"The Un-erasable Suit."**

Crucially, **all four entries required zero changes to ArchSig v0.6.0 itself**.

Watching the results roll in, one thought jumped straight out:

**"Wait—ArchSig is basically an algebraic-geometry calculator."**

Because you hand ArchSig what to observe (**Atom definitions**), what must hold (**Laws**), and what was observed (**ArchMaps**), anything expressible in that DSL—whether a distributed backend, a 5×5 lamp grid, a drum groove, or a chord progression—can be queried in the exact same way.

---

## 1. The Winner: "The Un-erasable Suit" — Turning a Pointless Repair into a Magic Trick

The trick uses a 5×5 Lights Out panel. Pressing any button toggles its own lamp and its orthogonal neighbors (up, down, left, right; edges do not wrap).

To design the trick, the contestant asked ArchSig a seemingly absurd question:

> **"Please repair a completely dark 5×5 board so that it stays completely dark."**

Common sense says: *"Do nothing."* Asking ArchSig for *all* ways to do that is where the magic begins.

### Minimal Input to ArchSig

Each lamp is modeled over the binary field `Fp(2)` (addition modulo 2, i.e., XOR). The Atom definition (`panel.atoms`) declares 25 lamps `x0` through `x24`, and the ArchMap (`panel.archmap`) records the all-dark snapshot `blank` (`0 mod 2` everywhere).

The Law (`panel.law`) states that all 25 lamps must remain `0`, and defines the allowed button presses `p0` through `p24` (for example, the top-left lamp `x0` is toggled by itself `p0`, its right neighbor `p1`, and its lower neighbor `p5`):

```text
law Lights using Board {
  invariant required dark0(b: Panel) { b.x0 == 0 mod 2 }
  // ... dark1 through dark24 ...

  change play(b: Panel, p0: Fp(2), p1: Fp(2), /* ... */, p24: Fp(2)) {
    allow b.x0 = b.x0 + p0 + p1 + p5;
    allow b.x1 = b.x1 + p0 + p1 + p2 + p6;
    // ... orthogonal toggle rules for all 25 cells ...
    allow b.x24 = b.x24 + p19 + p23 + p24;
  }
}
```

Writing the board as a column vector `x`, the press parities as `p`, and the toggle matrix as `M`, pressing buttons transforms the board to `x + Mp`. Keeping an all-dark board dark is simply `Mp = 0`.

Running `archsig solve`:

```sh
archsig lock
archsig solve --snapshot blank --change Lights.play --max-candidates 8
```

ArchSig returns **4 solutions**: do nothing, pattern **A**, pattern **B**, and **A + B**.

![How The Un-erasable Suit works: symmetric 5x5 toggle rule, patterns A and B found by ArchSig, and the single-lamp flip XOR table for all four suits](../assets/archsig_advent_day12_panel_trick_en.png)

For quick reference in plain text, here are patterns A and B (`●` marks the buttons to press) alongside the single-lamp flip XOR table:

```text
     A              B          XOR value added to readout
                               when flipping 1 lamp directly
 ● · ● · ●      ● ● · ● ●          3 2 1 2 3
 ● · ● · ●      · · · · ·          1 0 1 0 1
 · · · · ·      ● ● · ● ●          2 2 0 2 2
 ● · ● · ●      · · · · ·          1 0 1 0 1
 ● · ● · ●      ● ● · ● ●          3 2 1 2 3
```

### The Reveal: Turning "Where to Press" into "Where to Read"

Here is the twist. Overlay patterns **A** and **B** directly onto the board, and count whether the number of lit lamps under the black dots is even or odd.

Let `a` and `b` be the column vectors for patterns A and B, and define the 2-bit readout `q(x) = (aᵀx, bᵀx)`. Why can the spectator press any buttons as many times as they like without ever changing `q(x)`?

Because the wiring is **symmetric**. Whenever button `i` toggles lamp `j`, button `j` also toggles lamp `i`, so `Mᵀ = M`. Since `Ma = 0`, for any button sequence `p`:

$$
a^T(x + Mp) = a^T x + (M^T a)^T p = a^T x
$$

The exact same identity holds for `b`.

Now the trick is effortless (you can try it on paper right now):

1. Give pattern A weight `1` and pattern B weight `2`, mapping `0, 1, 2, 3` to **♠, ♥, ♣, ♦**.
2. Compute the XOR of the current board's readout and the spectator's suit number (e.g., current `1`, target `3` → `1 XOR 3 = 2`).
3. Pick **any single cell** marked with that value (`2`) in the right-hand table and flip its lamp directly (if it already matches, flip any `0` cell). All four values `0, 1, 2, 3` appear in the table, so this works from *any* starting board.
4. Let the spectator mash buttons freely. At the end, just check the parity of lit lamps on A and B to reveal the suit.

Even better, this uses **100% of the information capacity** of a 5×5 panel. Because the kernel dimension is 2, the image of `M` has dimension `25 − 2 = 23`, partitioning all boards into exactly 2²⁵⁻²³ = 4 reachable equivalence classes. Two boards yield the same readout if and only if they are reachable from each other by normal button presses.

**A repair answer (where to press to restore darkness) became an observation method (where to read an indestructible message).** That exact bridge leads straight into tomorrow's SHIGURE paper walkthrough.

---

## 2. Three Musical Entries: Rhythms and the 80/81 Syntonic Comma

The other three entries explored music as constraint geometry.

### Entry 2: "Drums Played on the Rests" — Removing a Triple-Hit While Preserving Every Pairwise Distance

Consider an 8-step looping drum pattern (`1` = hit, `0` = rest). The original groove is **`11100100`**, which has an awkward triple-hit (`111`) at the start.

The goal: remove all triple-hits while preserving the exact two-point correlation `C(d)` for every distance `d` (with indices wrapping modulo 8):

$$
C(d) = \sum\_i x\_i x\_{i+d}
$$

![Drums Played on the Rests diagram: 8-step circular rhythms comparing original 11100100 and complement 00011011, and how 3-point observation at d=3 separates triple-hit presence while d=4 does not](../assets/archsig_advent_day12_drum_rhythm_en.png)

```text
Original (triple-hit):   ● ● ● · · ● · ·   (11100100)
Alternative (on rests):  · · · ● ● · ● ●   (00011011)
```

Checking all 256 patterns yields exactly **8 solutions**: the inverted pattern **`00011011`**—literally playing *only on the original rests*—and its 7 cyclic rotations. Because the original pattern has 4 hits (half of 8), swapping hits and rests preserves every `C(d)`, and since the original had no triple-rest, the complement has no triple-hit.

Now add **one extra observation**: count how often three positions `i, i+1, i+d` are all hits simultaneously.
- At **`d = 4`**: both the original and all 8 alternatives give `1`—zero separation.
- At **`d = 3`**: the original gives `0`, while all 8 alternatives give `1`—**100% separation of triple-hit presence**.

Yet even with `d = 3`, 8 rotations share each readout. You can **decide whether a triple-hit exists** without being able to **reconstruct which exact steps were struck**—a crisp reminder that deciding a property and reconstructing full internal state are distinct problems.

---

### Entry 3: "The Unreturning C" — Writing a Continuation to Climb Back from 80/81

The final two entries show two independent AI agents hitting the exact same **just-intonation pitch drift (`80/81`)** and repairing it in opposite ways. Here is the side-by-side overview:

![Entries 3 and 4 diagram: extending a chord progression to return from the 80/81 syntonic comma vs. unplayed chords collapsing tuning freedom from 4 choices to 1](../assets/archsig_advent_day12_comma_chords_en.png)

In just intonation (major triads `4 : 5 : 6`, minor triads `10 : 12 : 15`), play the classic progression `C → F → Dm → G → C`, keeping every shared note between adjacent chords at the exact same pitch (modulo octaves). Starting from `C = 270 Hz`:

| Chord | C | F | Dm | G | Final C |
| --- | ---: | ---: | ---: | ---: | ---: |
| Root frequency (Hz) | `270` | `360` | `300` | `400` | **`800/3` (~`266.67`)** |

You returned to C, yet the final C is **`80/81` times** the starting pitch (the *syntonic comma*, about 21.5 cents flat).

Rather than altering the first half, the contestant asked to **extend the piece** by at most 5 transitions back to C, requiring adjacent chords to share a common tone and forbidding immediate backtracking to the chord two steps earlier (including across the loop seam).

Out of **19 valid continuations**, **only 1** yields a second-half ratio of `81/80` and lands back on the exact starting `270 Hz` C:

> **First half**: `C → F → Dm → G → C` (ratio `80/81`)
> **Returning continuation**: **`→ Em → G → Dm → Am → C`** (ratio `81/80`, net `1`)

(Dropping the no-backtracking rule yields 7 returning paths out of 133, including simply reversing the first half via `G → Dm → F → C`.)

---

### Entry 4: "Breathe on D" — Unplayed Chords Narrow Tuning Choices from 4 Down to 1

The fourth agent independently hit the exact same `80/81` drift, but chose a different repair: assign one fixed root pitch to each chord on an instrument, require all common tones between chords in the instrument's repertoire to match, and allow **exactly one chord pair** to break that rule.

Around `C → Am → Dm → G → C`, the product of root ratios is again `80/81`, so all four pairs cannot hold simultaneously. Which single pair can you relax?

| Chords supported by the instrument | Single pair that can be relaxed so the rest holds | Choices |
| --- | --- | ---: |
| `C, Am, Dm, G` (the 4 chords in the song) | `C–Am`, `Am–Dm`, `Dm–G`, or `G–C` | **4** |
| Add **`F`** (never played in the song) | `Dm–G` or `G–C` | **2** |
| Add **`Em`** (never played in the song) | `Am–Dm` or `Dm–G` | **2** |
| Add **both `F` and `Em`** (all 6 chords) | **`Dm–G`** (adjusting D between Dm and G only) | **1** |

Adding `F` creates an alternate path `C–F–Am` that locks the `C–Am` ratio even if you relax `C–Am` directly. Two chords that are *never played in the song* collapse the instrument's tuning freedom from 4 choices down to 1 (`Dm–G`).

Software engineers know this feeling well: a shared component or invariant that is not even invoked on the current screen quietly locks down which single place you are allowed to edit.

---

## 3. Separating What ArchSig Computed from What the Contestants Built

To keep claims transparent, here is the exact boundary between what **ArchSig v0.6.0** solved and what the contestants implemented around it:

| Entry | Computed by ArchSig v0.6.0 | Built by the contestant / experiment script |
| --- | --- | --- |
| **The Un-erasable Suit** | Solved for all 4 all-dark-preserving press patterns over `Fp(2)` (`solve`) | Reinterpreting presses as readout masks, suit encoding, 1-lamp flip table |
| **Drums Played on the Rests** | Searched beat patterns satisfying the constraints | Designing 2-point vs. 3-point observation comparisons, enumeration, audio synthesis |
| **The Unreturning C** | Solved root frequency ratios for specified chord sequences and common-tone constraints | Enumerating ≤5-step continuations with no-backtracking rules, audio synthesis |
| **Breathe on D** | Checked satisfiability and root pitches for each repertoire + relaxed pair | Designing the 4-to-6 chord comparison matrix, pair enumeration, audio synthesis |

These four models are small finite-computation illustrations verified on paper and by script; they are outside the Lean formalization, perceptual listening tests, and the main OSS evaluation counts.

---

## 4. Reproduce and Verify Locally

The verification script and the complete ArchSig workspace for the 5×5 light panel (`panel.atoms`, `panel.law`, `panel.archmap`) live in the repository under `outreach/paper/shigure/applications/`. With Python 3.10+ (standard library only), you can verify all four entries—and pass `--archsig` to re-solve the 5×5 panel live with your ArchSig v0.6.0 binary:

```sh
cd outreach/paper/shigure/applications
python3 -B check.py
python3 -B check.py --archsig /path/to/archsig
```

Expected output:

```text
panel [0, 15396526, 22708917, 28339227] CLI matched
rhythm [8, 8, 0]
continuation 19 [('C', 'F', 'Dm', 'G', 'C', 'Em', 'G', 'Dm', 'Am', 'C')]
exception () [('Am', 'Dm'), ('C', 'Am'), ('C', 'G'), ('Dm', 'G')]
exception ('F',) [('C', 'G'), ('Dm', 'G')]
exception ('Em',) [('Am', 'Dm'), ('Dm', 'G')]
exception ('F', 'Em') [('Dm', 'G')]
```

---

## Wrap-Up & Tomorrow's Preview: Deep-Dive into the SHIGURE Paper

If there is one takeaway from the ArchSig Cup, it is this:

- **Change the domain, keep the geometry**: Whether you model a backend service, a 5×5 lamp panel, a drum groove, or just-intonation chords, anything expressible in Atom definitions, Laws, and ArchMaps can be queried with the exact same unmodified tool.
- **One question's solution powers the next question**: Just as a repair pattern on the light panel became an indestructible observation readout, the geometric structure behind an answer is what connects one stage of reasoning to the next.

Tomorrow, on **Day 13 ("[New Paper Guide] Inside the SHIGURE Paper: Connecting Software Architecture Analysis and Evolution in One Geometry")**, we walk through our newly published preprint (**arXiv:2612.22869** / Zenodo) from start to finish—connecting today's magic and music directly to real-world verification, repair, and test synthesis on Ethereum's Geth (`EIP-4895`). Stay tuned!

---

- **Repository Home**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 Release**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
