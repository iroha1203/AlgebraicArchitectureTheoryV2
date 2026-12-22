import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySensorRows
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryCircuitMaps
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryLawMaps

/-! # Preserving the detector attached to a law (Example 22.2b)

## Implementation notes

A detector is given by syntax. The comparison of syntax uses the same
Atom equivalence as the structural layer. A positive sample annotation
must be carried to the transported list. There is no additional map on
observations to choose. The equality of all matching acceptance bits
follows from these tests and correctness of each endpoint.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Geometry.Sensors

open Circuit

variable {A B C : Type u} {L M N : LawTypes.{u}}

/-- Comparison on the finite probes, in addition to the term-input tests. -/
structure Preserves (s : Sensors A L) (t : Sensors B M) (e : A ≃ B) (f : LawMap L M) :
    Prop where
  /-- The actual detector syntax is preserved, including all branches. -/
  code : ∀ i l, (s.code i l).transport e = t.code (f.index i) (f.detector i l)
  /-- The image of every annotated input carries the corresponding probe. -/
  sample : ∀ i x d, s.sample i x = some d →
    t.sample (f.index i) (f.input i x) = some (move e d)

/-- Identity transport keeps both syntax and input annotations. -/
theorem preserves_id (s : Sensors A L) :
    s.Preserves s (Equiv.refl A) (LawMap.identity L) where
  code _ _ := Code.transport_refl _
  sample i x d h := by rw [move_refl]; exact h

variable {s : Sensors A L} {t : Sensors B M} {v : Sensors C N}
  {e : A ≃ B} {g : B ≃ C} {f : LawMap L M} {k : LawMap M N}

/-- The comparison uses componentwise composition of the existing graphs. -/
theorem Preserves.comp (h : s.Preserves t e f) (p : t.Preserves v g k) :
    s.Preserves v (e.trans g) (f.comp k) where
  code i l := by rw [Code.transport_trans, h.code]; exact p.code _ _
  sample i x d b := by rw [move_trans]; exact p.sample _ _ _ (h.sample i x d b)

/-- Every signed observation gives precisely the transported acceptance bit. -/
theorem Preserves.answers_iff (h : s.Preserves t e f) {a : Equations L} {b : Equations M}
    (ha : s.Valid a) (hb : t.Valid b) (i : L.Index) (l : L.Detector i) (d : Datum A) :
    t.answers (f.index i) (f.detector i l) (move e d) ↔ s.answers i l d := by
  rw [hb.bits, ← h.code, Code.accepts_iff, ha.bits]

/-- If endpoint configurations and selected labels correspond, matching accepted
observations correspond for the chosen equation on the actual objects. -/
theorem Preserves.observation_iff (h : s.Preserves t e f)
    {a : Equations L} {b : Equations M} (ha : s.Valid a) (hb : t.Valid b)
    (i : L.Index) (l : f.detector i (a.detector i) = b.detector (f.index i))
    {c : Configuration A} {r : Configuration B} (p : c.transport e = r) (d : Datum A) :
    (Matches (move e d) r ∧ t.answers (f.index i) (b.detector (f.index i)) (move e d)) ↔
      Matches d c ∧ s.answers i (a.detector i) d := by
  rw [← p, matches_iff, ← l, h.answers_iff ha hb]

end SHIGURE.Reconstruction.Geometry.Sensors
