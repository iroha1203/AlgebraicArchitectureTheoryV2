import Formal.SHIGURE.Part4.HomologicalFoundations.PrismWalls
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismSigma
import Formal.SHIGURE.Part4.HomologicalFoundations.CotangentStage

/-! # Ends of the prism for the underlying pointed sets (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Prism
open PolynomialResolution CategoryTheory
universe u

variable {k : Type u} [CommRing k] (B : CommAlgCat.{u} k)

/-- The pointed section of iterated evaluation. -/
def chosen : ∀ n : ℕ, B → stage B n
  | 0 => id
  | n+1 => point B n ∘ chosen n

/-- The pointed section is usable on polynomial coefficients. -/
theorem chosen_zero (n : ℕ) : chosen B n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [chosen, Function.comp_apply, ih, point_zero]

/-- The augmentation of a chosen coefficient is the coefficient itself. -/
theorem chosen_split (n : ℕ) (x : B) : pull B (empty n) (chosen B n x) = x := by
  induction n with
  | zero =>
    have e : empty 0 = OrderHom.id := OrderHom.ext _ _ (funext fun i => Fin.elim0 i)
    rw [e, pull_id]
    rfl
  | succ n ih =>
    simp only [chosen, Function.comp_apply, point, map_sub, Cotangent.augment_name,
      ih, map_zero, sub_zero]

/-- Each face of a chosen label is chosen in the previous degree. -/
theorem drop_chosen (n i : ℕ) (hi : i ≤ n) (x : B) :
    drop B n i (chosen B (n+1) x) = chosen B n x := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact drop_point B 0 _
  | succ n ih =>
    change drop B (n+1) i (point B (n+1) (chosen B (n+1) x)) = _
    cases i with
    | zero => rw [drop_point]
    | succ i =>
      rw [drop_point_succ B _ _ (by omega), ih i (by omega)]
      rfl

/-- The end of the last piece is the chosen representative of the augmentation. -/
theorem cone_finish (n : ℕ) (x : stage B (n+1)) :
    drop B (n+1) (n+1) (cone B (n+1) n x) =
      chosen B (n+1) (pull B (empty (n+1)) x) := by
  induction n with
  | zero =>
    rw [cone_first, drop_point_succ B _ _ le_rfl]
    rfl
  | succ n ih =>
    rw [cone_next, drop_point_succ B _ _ le_rfl, ih]
    change point B (n+1) (chosen B (n+1) (pull B (empty (n+1))
      (pull B (SimplexCategory.δ (0 : Fin (n+2))).toOrderHom x))) = _
    exact congrArg (fun y => point B (n+1) (chosen B (n+1) y))
      (DFunLike.congr_fun (pull_empty B (SimplexCategory.δ (0 : Fin (n+2))).toOrderHom) x)

/-- The pointed prism on the coefficient ring. -/
def pointed : Step (X := fun n => stage B (n+1)) (fun n i => face B n i)
    (fun _ => id) (fun n x => chosen B (n+1) (pull B (empty (n+1)) x)) where
  h n i := cone B (n+1) i
  start n x := drop_point B (n+1) x
  finish := cone_finish B
  inner := cone_inner B
  low := cone_low B
  high := cone_high B

end SHIGURE.Transitivity.Prism
