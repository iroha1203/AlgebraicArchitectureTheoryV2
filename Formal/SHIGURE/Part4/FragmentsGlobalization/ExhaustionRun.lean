import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionRows
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionPairMap

/-! # Evaluation commutes with both restrictions in Construction 13.4 -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open CategoryTheory Ariadne.Piece
namespace Equations
variable {I : Type u} {J : Type v} {A : I → Type w} {B : J → Type t}
  [∀ i, AddCommGroup (A i)] [∀ j, AddCommGroup (B j)]
variable {L : Rows A B} (c : Schedule L)

/-- Evaluate the full system of preservation equations. -/
def global (L : Rows A B) : (∀ i, A i) →+ (∀ j, B j) where
  toFun x j := L.run j (cut A (L.reads j) x)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

/-- Evaluate only retained equations, using the same row maps. -/
def localMap (n : ℕ) : Values A (c.vars n) →+ Values B (c.eqs n) where
  toFun x j := L.run j.val (res A (c.ready n j.val j.property) x)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

/-- Evaluation of a retained equation uses precisely its original arguments. -/
theorem cut_global (n : ℕ) (x : ∀ i, A i) :
    localMap c n (cut A (c.vars n) x) = cut B (c.eqs n) (global L x) := rfl

/-- Restriction from any later stage commutes with evaluation. -/
theorem res_local {n m : ℕ} (h : n ≤ m) (x : Values A (c.vars m)) :
    localMap c n (res A (c.inc h) x) = res B (c.more h) (localMap c m x) := rfl

end Equations

end SHIGURE.Exhaustion
