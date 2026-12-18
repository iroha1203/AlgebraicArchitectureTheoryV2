import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Scan
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Clear

/-! # Isolating a divisor of the remaining block

## Implementation notes

A round either isolates the first invariant factor or gives a strictly
smaller pivot. In the last branch the bad entry of the remaining block
becomes visible in the first row only after clearing both axes.
Well-founded recursion is on pivot values, independent of the dimensions.
-/

namespace SHIGURE.Smith

universe u
variable {R : Type u} [CommRing R] {m n : ℕ}

/-- An isolated normalized pivot with the divisibility needed for the next stage. -/
structure Split (D : Strategy R) (A : Mat R (m+1) (n+1)) where
  /-- First invariant factor. -/
  pivot : R
  /-- Remaining rectangular block. -/
  rest : Mat R m n
  /-- The pivot has the normalization required by the coefficient ring. -/
  normal : D.normal pivot
  /-- Every entry of the remaining block is divisible by the pivot. -/
  divides : ∀ i j, pivot ∣ rest i j
  /-- Full transformation including any earlier improvements. -/
  change : Transform A (border pivot rest)

namespace Strategy

variable [DecidableEq R] (D : Strategy R)

/-- One round in the pivot procedures of Lemmas 19.6 and 21.24. -/
def advance (A : Mat R (m+1) (n+1)) (ha : D.normal (A 0 0)) :
    Split D A ⊕ Result A (fun B => D.normal (B 0 0) ∧ D.smaller (B 0 0) (A 0 0)) := by
  letI : DecidableRel (fun a b : R => a ∣ b) := D.toArithmetic.divides
  match scan (fun i => A 0 0 ∣ A i 0) with
  | .inr i => exact .inr (D.improve A i.val ha i.property)
  | .inl hc =>
    match scan (fun j => A 0 0 ∣ A 0 j) with
    | .inr j => exact .inr (D.improveRow A j.val ha j.property)
    | .inl hr =>
      let r := D.toArithmetic.clear A hc hr
      let B := tail r.mat
      have f : Transform A (border (A 0 0) B) := r.spec ▸ r.change
      match scanBlock (fun i j => A 0 0 ∣ B i j) with
      | .inl hd => exact .inl ⟨A 0 0, B, ha, hd, f⟩
      | .inr x =>
        let t := expose (A 0 0) B x.val.1 x.val.2 x.property
        have e := t.spec.1
        let k := D.improveRow t.mat x.val.2.succ (e.symm ▸ ha) (by rw [e]; exact t.spec.2)
        exact .inr ⟨k.mat, (f.trans t.change).trans k.change,
          k.spec.1, by simpa only [e] using k.spec.2⟩

/-- Repeat until the leading entry divides the remaining block. The recursion
is on the matrix ordered by its pivot, with a proof that the pivot is normalized
at every recursive call. -/
def isolate (A : Mat R (m+1) (n+1)) (ha : D.normal (A 0 0)) : Split D A :=
  let wf := InvImage.wf (fun B : Mat R (m+1) (n+1) => B 0 0) D.wf
  wf.fix (C := fun B => D.normal (B 0 0) → Split D B) (fun B recur hb =>
    match D.advance B hb with
    | .inl s => s
    | .inr r =>
      let t := recur r.mat r.spec.2 r.spec.1
      ⟨t.pivot, t.rest, t.normal, t.divides, r.change.trans t.change⟩) A ha

end Strategy
end SHIGURE.Smith
