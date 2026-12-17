import Formal.SHIGURE.Part4.Ariadne.ReplacementVectorData
import Formal.SHIGURE.Part4.Ariadne.ReplacementAllScopes
import Formal.SHIGURE.Part4.Ariadne.CellDiagramWhole

/-! # Matching and conflicting permissions in Corollary 11.25 -/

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

/-- Taking both pieces equal to the original presentation retains every
primitive declaration, including candidates outside the chosen scope. -/
def wholeCommon (D : Layout K) (R : Edge V → (A ≃ᵃ[k] A)) (c : K.F → A)
    (S : Set D.Candidate) :
    Common D R c S D R c S (Closed.whole K) (Closed.whole K) where
  map := 𝟭q V
  face := id
  law f := by rw [Prefunctor.mapPath_id, Prefunctor.mapPath_id]; rfl
  ref _ := rfl
  fixed _ h := h
  candidate _ h := h
  edges := Set.ext fun e => ⟨fun _ => ⟨trivial,trivial⟩,fun _ => ⟨e,rfl⟩⟩
  faces _ := ⟨trivial,trivial⟩
  permissions _ := Iff.rfl

/-- A shared candidate cannot be declared free on one side and forbidden
on the other, regardless of the proposed renaming. -/
theorem incompatible (e : D.Candidate) :
    ¬Nonempty (Common D R c Set.univ M Q d ∅ U W) :=
  fun ⟨C⟩ => (C.permissions e).mpr trivial

/-- The permission test in Theorem 11.9 fails even for an unchanged
reading when every object is excluded after replacement. -/
theorem incompatible_over {I B : Type*} [Groupoid I] [Groupoid B] (β : I ⥤ B) (x : I) :
    ¬Nonempty (Over β β Set.univ ∅) :=
  fun ⟨e⟩ => e.pF x trivial

end SHIGURE.Ariadne.Replacement
