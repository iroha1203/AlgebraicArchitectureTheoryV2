import Formal.SHIGURE.Part4.Ariadne.BlockStepData
import Formal.SHIGURE.Part4.Ariadne.BlockStepRefinement
import Formal.SHIGURE.Part4.Ariadne.ReassembleEquivalence

/-! # Comparing direct and iterated projection in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.BlockStep
open Assembly Blocks Fiber
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
open Recode
variable {W : Closed K} {S T : Set L.Candidate}
open Reassemble Unify
variable {I J' : Type*}
  (C : J → Chart k L H)
  (out : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (cover : Closed.Covers (fun i => (C i).U))
  (D : J' → Chart k L H)
  (out' : ∀ i j, j ≠ i → (D j).U.edges ⊆ (D i).O)
  (cov' : Closed.Covers (fun j => (D j).U))
  (r : I → J) (j : J')
  (localOut : ∀ i i', i' ≠ i → (C (r i')).U.edges ⊆ (C (r i)).O)
  (hc : Closed.union (fun i => (C (r i)).U) = (D j).U)


/-- Equality after forgetting the scope proof on every child detects
equality of all strictly matched points and all matched vertex labels. -/
theorem by_members {M : Type*} [Category M] (S : Set L.Candidate)
    {F G : M ⥤ Glue C S}
    (h : ∀ i, F ⋙ member C S i ⋙ ObjectProperty.ι ((C i).Allowed S) =
      G ⋙ member C S i ⋙ ObjectProperty.ι ((C i).Allowed S)) : F = G := by
  apply detect C S
  · intro A
    apply Glue.ext
    funext i
    exact CategoryTheory.Functor.congr_obj (h i) A
  · intro a b f i
    have e := CategoryTheory.Functor.congr_hom (h i) f
    have hl := congrArg (fun g => label g) e
    dsimp only at hl
    rw [label_comp, label_comp, label_eqToHom, label_eqToHom, zero_add, add_zero] at hl
    exact hl

/-- Separation after projection to the parent is selection of the
original child family, simultaneously on all vertex components. -/
theorem project_separate (S : Set L.Candidate) :
    coordinates D out' S ⋙ member D S j ⋙
      separate (fun i => C (r i)) localOut (D j) hc S =
      coordinates C out S ⋙ select C S r := by
  apply by_members (fun i => C (r i)) S
  intro i
  exact project_subchart (D j) (C (r i)) (Regional.inside _ hc i) S

end SHIGURE.Ariadne.BlockStep
