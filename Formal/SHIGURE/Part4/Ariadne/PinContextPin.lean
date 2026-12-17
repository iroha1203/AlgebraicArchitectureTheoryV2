import Formal.SHIGURE.Part4.Ariadne.PinContextRestrict

/-! # The literal point environment as a region in Proposition 11.10 -/

noncomputable section
namespace SHIGURE.Ariadne.Pin
open Quiver AffineTower
universe u v w t r s i j
variable {V : Type u} [Quiver.{v} V]
variable {K : Cells.{u,v,r,s} V} (D : Layout K)
variable {k : Type w} [Field k] {A : Type t} [AddCommGroup A] [Module k A]
  (R : Edge V → (A ≃ᵃ[k] A)) (c : K.F → A) (v : Edge V → A)
variable {x y : V}

/-- Keep the old vertices and primitive edges. -/
def oldMap : V ⥤q Node D where
  obj x := ⟨x⟩
  map e := Sum.inl e

/-- On old paths the two descriptions of inclusion agree. -/
theorem oldMap_path (a : Path x y) : (oldMap D).mapPath a = (embed D).path a := by
  induction a with
  | nil => rfl
  | @cons y z a e h =>
    change ((oldMap D).mapPath a).cons ((oldMap D).map e) =
      ((embed D).path a).cons ((oldMap D).map e)
    rw [h]

/-- The old laws, reference operations and permissions are all
inherited in the enlarged presentation, for any prescribed vector. -/
def pinRegion : Region D R c (layout D) (reference D R v) (compareAt D c) where
  map := oldMap D
  face := Sum.inl
  law f := by
    rw [oldMap_path, oldMap_path]
    rfl
  ref := reference_old D R v
  fixed e he := (edge_part D D.P e).mpr he
  candidate e he := Or.inl ⟨e, he, rfl⟩

/-- Proposition 11.10. The scope needed by the actual comparison
criterion is precisely the old permission set on shared candidates. -/
theorem pin_same (S : Set D.Candidate) (e : D.Candidate) :
    candidateName D R c (layout D) (reference D R v) (compareAt D c)
      (pinRegion D R c v) e ∈ scope D S ↔ e ∈ S :=
  scope_shared D S e

end SHIGURE.Ariadne.Pin
