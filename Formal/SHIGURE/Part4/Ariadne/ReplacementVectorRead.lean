import Formal.SHIGURE.Part4.Ariadne.ReplacementVectorData

/-! # Retained affine operations and the strict existence test -/

noncomputable section
namespace SHIGURE.Ariadne.Replacement
open Quiver AffineTower CategoryTheory
universe u v w t r s i j
variable {V : Type u} [Quiver.{v} V] {K : Cells.{u,v,r,s} V} {D : Layout K}
  {k : Type w} [Field k] {A : Type t} [AddCommGroup A] [Module k A]
  {R : Edge V → (A ≃ᵃ[k] A)} {c : K.F → A} {S : Set D.Candidate}
  {Y : Type i} [Quiver.{j} Y] {T : Cells Y} {M : Layout T}
  {Q : Edge Y → (A ≃ᵃ[k] A)} {d : T.F → A}
  {U W : Closed T} {σ : Set M.Candidate}

variable (C : Common D R c S M Q d σ U W)
  (P : Edge Y → (A ≃ᵃ[k] A))
  (a : ∀ f, (word Q (T.left f)).linear = (word Q (T.right f)).linear)
local notation "H" => frame P Q T d a
local notation "J" => U.inter W

/-- Actual affine coordinates distinguish all repairs on the overlap. -/
theorem vector_injective : Function.Injective (vector C P a) := by
  intro x y h
  apply LocalRepair.ext_inside
  rintro ⟨b,hb⟩
  obtain ⟨e,rfl⟩ := (show b ∈ Set.range (Pin.link C.map) from C.edges.symm ▸ hb)
  exact (local_shift P a x _).trans
    ((congrArg (fun z => shift k z * Q (Pin.link C.map e)) (congrFun h e)).trans
      (local_shift P a y _).symm)

include C in
/-- Corollary 11.25 uses precisely the two shared affine images of the
actual permitted pieces, without any choice of a separating map. -/
theorem vector_exists (b : Closed.Covers (Mayer.pieces U W)) :
    Nonempty (Repair H M σ) ↔
      (Set.range (inside M H σ U W (vector C P a)) ∩
       Set.range (exterior M H σ U W (vector C P a))).Nonempty :=
  exists_iff M H σ U W b _ (vector_injective C P a)

end SHIGURE.Ariadne.Replacement
