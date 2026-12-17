import Formal.SHIGURE.Part4.Ariadne.ExportedData
import Formal.SHIGURE.Part4.Ariadne.UnifyExample
import Formal.SHIGURE.Part4.Ariadne.RenameExample

/-! # Detecting vertex automorphisms after transfer in Theorem 11.9 -/

noncomputable section
namespace SHIGURE.Ariadne.Exported
open CategoryTheory CellExample ReferenceExample Relabel
universe u
variable (k : Type u) [Field k]

/-- For the repeated full chart, use identical names and keep both
loops as candidates. -/
theorem marking : Marking (Rename.same (1 : Multiplicative k)) freeLayout freeLayout where
  vertices _ := Iff.rfl
  edges _ := Iff.rfl
  candidates _ := Iff.rfl

/-- A loop automorphism at the empty scope remains distinguishable
from the identity after encoding, transfer and recovery. -/
theorem detect (g : Multiplicative k) :
    let F := fun _ : Bool => repeatedChart k
    let p := repeated_external k
    let c := (repeated_cover k).1.2
    let D := marking k
    let T := Unify.coordinates F p ∅ ⋙ transfer F p c F p D ∅ ⋙
      Unify.recover F p c (scope D ∅)
    T.map (loopAction g) = T.map (𝟙 (staticRepair (Multiplicative k))) ↔ g = 1 := by
  intro F p c D
  rw [actual]
  constructor
  · intro e
    have he := (Relabel.fullyFaithful D ∅).map_injective e
    exact congrArg (fun f : staticRepair (Multiplicative k) ⟶ staticRepair (Multiplicative k) =>
      arrow (f.app vertex)) he
  · rintro rfl
    apply congrArg (forward D ∅).map
    exact Reident.ext fun _ => arrow_injective rfl

end SHIGURE.Ariadne.Exported
