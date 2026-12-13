import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSortLaws
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedPathObservationFixture

/-! # Removing scalar Laws while keeping both observation symbols

## Implementation notes

Use the original closed context of the two-observation presentation in both
fibers of Proposition 7.9(4). Its empty list of native axioms allows zero
observations in every rank. The same independent natural model can therefore
test both choices of arithmetic declarations without retyping the primitives.
-/

noncomputable section
namespace SHIGURE.PolynomialRealizations.ArithmeticLawOnlyExample

open CategoryTheory DeclarationContext SemanticChanges
open ContextEquations (onSorts allSorts empty_le_allSorts)
open NativeCopyingTotalConsumers.ObservationFixture (chosen ctx point Index)

/-- Both observations are total operations in the original presentation of Construction 7.5. -/
local instance noRelations (i : Index) : IsEmpty (chosen.presentation i).signature.Rel :=
  ⟨fun r => nomatch r⟩

/-- The chosen presentation needs no partial operation for either observation. -/
local instance noPartials (i : Index) : IsEmpty (chosen.presentation i).signature.Partial :=
  ⟨fun p => nomatch p⟩

local notation "L" => onSorts chosen (1 : ℤ)
local notation "small" => ContextEquations.empty (onSorts chosen (1 : ℤ)) ctx
local notation "large" => allSorts chosen (1 : ℤ) ctx

/-- Independent integer models with both original observations zero on every test algebra. -/
def model (n : ℕ) : NaturalModels ℤ (Selected.theory (ctx.val point)) :=
  ⟨fun _ => n, ⟨{
    total := fun _ => {
      app := fun _ _ _ _ _ => 0
      naturality := fun f _ _ => map_zero f }
    quantity := fun q => nomatch q.val }, by
      intro S _ _ name
      exact nomatch name.val.val⟩⟩

/-- The two arithmetic contexts of Proposition 7.9(4) retain the same native
theory, including the state and value sorts and both observation names. -/
theorem same_theory :
    ((L).atIndex small point).theory = ((L).atIndex large point).theory := rfl

/-- On each nonzero sort the integer unit violates x+x=1•x. Conversely
the empty coordinate family enforces every equation on every algebra. -/
theorem allSorts_free_iff (A : NaturalModels ℤ (Selected.theory (ctx.val point))) :
    ((L).atIndex large point).free (RingHom.id ℤ) A ↔ ∀ s, A.1 s = 0 := by
  constructor
  · intro h s
    by_contra hn
    let j : ((L).atIndex large point).index := ⟨(s.val, false), s.property⟩
    have e := congrFun (h j ℤ ⟨fun _ _ => 1⟩) (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin (A.1 s))
    change (1 : ℤ) + 1 = algebraMap ℤ ℤ 1 * 1 at e
    norm_num at e
  · intro h j S _ _ x
    funext a
    exact (Nat.not_lt_zero _ (lt_of_lt_of_eq a.isLt (h _))).elim

/-- The large fiber is inhabited in rank zero, even with all named Laws active. -/
def rankZero : (((L).atIndex large point).free (RingHom.id ℤ)).FullSubcategory :=
  ⟨model 0, (allSorts_free_iff (model 0)).mpr (fun _ => rfl)⟩

/-- Forgetting only the extra Laws admits the same natural observations in rank one. -/
def rankOne : (((L).atIndex small point).free (RingHom.id ℤ)).FullSubcategory :=
  ⟨model 1, fun j => False.elim j.property⟩

/-- The rank-one model just admitted violates the original Law at the state sort. -/
theorem rankOne_rejected : ¬ ((L).atIndex large point).free (RingHom.id ℤ) rankOne.obj := by
  intro h
  exact Nat.one_ne_zero ((allSorts_free_iff rankOne.obj).mp h ⟨false, Set.mem_univ _⟩)

/-- The inclusion in Construction 7.5 is strict even with identical native signatures.
The first name of the state equation already prevents the reverse inclusion. -/
theorem law_only_strict : small < large := by
  refine lt_of_le_not_ge (empty_le_allSorts chosen (1 : ℤ) ctx) ?_
  intro back
  have kept : (false, false) ∈ (large).val.2 point := Set.mem_univ _
  exact back.2 point kept

/-- The actual inclusion gives a permitted pullback on both kinds of models.
Even the underlying identity cannot serve as the reverse map. -/
theorem law_only_direction :
    ArithmeticTheory.Permitted (S := (L).atIndex small point) (T := (L).atIndex large point)
      ((L).inclusion (empty_le_allSorts chosen (1 : ℤ) ctx) point) ∧
    ¬ ArithmeticTheory.Permitted (S := (L).atIndex large point) (T := (L).atIndex small point)
      (𝟙 ((L).atIndex small point).theory) := by
  refine ⟨(L).keeps (ContextEquations.onSorts_supported chosen (1 : ℤ)) _ _, fun h => ?_⟩
  have e := h.1 ℤ (RingHom.id ℤ) rankOne.obj rankOne.property
  change ((L).atIndex large point).free (RingHom.id ℤ)
    ((PolynomialTheory.modelPullback (R := ℤ) (𝟙 ((L).atIndex small point).theory)).obj
      rankOne.obj) at e
  rw [PolynomialTheory.modelPullback_id] at e
  exact rankOne_rejected e

end SHIGURE.PolynomialRealizations.ArithmeticLawOnlyExample
