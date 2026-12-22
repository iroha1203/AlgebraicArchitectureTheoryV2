import Formal.SHIGURE.Part7.LocalReconstruction.GeometryCircuits
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryLaws

/-! # Reading finite detectors and testing their direction (Example 22.2b)

## Implementation notes

The syntax, its acceptance bits and the input annotations have separate
tables. A law input need not itself be a circuit datum. An annotated
input must agree with the indicated observation. Soundness covers every
signed list, whether it occurs as an annotation or not. The residual
failure predicate will be computed from the independent context readings.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Geometry

open Circuit

/-- The detector portion of the third layer, before correctness checks. -/
structure Sensors (A : Type u) (L : LawTypes.{u}) where
  /-- Finite detector syntax at each label. -/
  code : ∀ i, L.Detector i → Code A
  /-- Probe acceptance at each label, with no access to an object. -/
  answers : ∀ i, L.Detector i → Datum A → Prop
  /-- The signed observation represented by an input, when supplied. -/
  sample : ∀ i, L.Input i → Option (Datum A)

namespace Sensors

variable {A I : Type u} {L : LawTypes.{u}}

/-- The two ways of reading a signed observation agree on their common domain. -/
structure Valid (s : Sensors A L) (e : Equations L) : Prop where
  /-- Every probe answer is determined by finite syntax. -/
  bits : ∀ i l d, s.answers i l d ↔ (s.code i l).Accepts d
  /-- Each annotated term input has the recorded acceptance bit. -/
  input : ∀ i x d, s.sample i x = some d → ∀ l, e.detects i l x ↔ s.answers i l d

/-- Every acceptance of a matching finite observation refutes the selected equation. -/
def Sound (s : Sensors A L) (e : Equations L) (config : I → Configuration A)
    (fails : I → L.Index → Prop) : Prop :=
  ∀ i o d, Matches d (config o) → (s.code i (e.detector i)).Accepts d → fails o i

/-- For consistent tables it suffices to test just the reported probe answers. -/
theorem Valid.sound_iff {s : Sensors A L} {e : Equations L} (h : s.Valid e)
    (config : I → Configuration A) (fails : I → L.Index → Prop) :
    s.Sound e config fails ↔
      ∀ i o d, Matches d (config o) → s.answers i (e.detector i) d → fails o i :=
  ⟨fun p i o d m a => p i o d m ((h.bits i _ d).mp a),
    fun p i o d m a => p i o d m ((h.bits i _ d).mpr a)⟩

/-- The same conclusion follows from a detection on an annotated input. -/
theorem Valid.refutes {s : Sensors A L} {e : Equations L} (h : s.Valid e)
    {config : I → Configuration A} {fails : I → L.Index → Prop}
    (p : s.Sound e config fails) {i : L.Index} {o : I} {x : L.Input i} {d : Datum A}
    (a : s.sample i x = some d) (m : Matches d (config o))
    (b : e.detects i (e.detector i) x) : fails o i :=
  (h.sound_iff config fails).mp p i o d m ((h.input i x d a _).mp b)

/-- Every ordinary family of input tests permits a circuit component with no detections. -/
def silent (A : Type u) (L : LawTypes.{u}) : Sensors A L :=
  ⟨fun _ _ => .reject, fun _ _ _ => False, fun _ _ => none⟩

/-- Attaching silent detectors does not restrict an independent term domain. -/
theorem silent_valid (A : Type u) (e : Equations L) : (silent A L).Valid e :=
  ⟨fun _ _ _ => Iff.rfl, fun _ _ _ h => nomatch h⟩

/-- The empty detector makes no claim about residuals. -/
theorem silent_sound (e : Equations L) (config : I → Configuration A)
    (fails : I → L.Index → Prop) : (silent A L).Sound e config fails :=
  fun _ _ d _ h => False.elim (Code.reject_never d h)

/-- A syntax value, every single acceptance bit, and each optional observation. -/
def rows (A : Type u) (L : LawTypes.{u}) : Rows (Sensors A L) :=
  ((Rows.family fun i => Rows.entries fun _ : L.Detector i => Code A).pair
    ((Rows.family fun i => Rows.entries fun _ : L.Detector i × Datum A => Prop).pair
      (Rows.family fun i => Rows.entries fun _ : L.Input i => Option (Datum A)))).pack
    { toFun := fun p => ⟨p.1, fun i l d => p.2.1 i (l, d), p.2.2⟩
      invFun := fun s => (s.code, (fun i t => s.answers i t.1 t.2), s.sample)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Syntax correctness can be tested directly on the singleton table outputs. -/
theorem valid_iff (t : (rows A L).Data) (e : Equations L) :
    ((rows A L).assemble t).Valid e ↔
      (∀ i l d, (t.2.1 i).value (l, d) ↔ ((t.1 i).value l).Accepts d) ∧
      ∀ i x d, (t.2.2 i).value x = some d → ∀ l,
        e.detects i l x ↔ (t.2.1 i).value (l, d) :=
  ⟨fun h => ⟨h.bits, h.input⟩, fun h => ⟨h.1, h.2⟩⟩

end Sensors

end SHIGURE.Reconstruction.Geometry
