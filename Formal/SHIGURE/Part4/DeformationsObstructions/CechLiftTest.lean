import Formal.SHIGURE.Part4.DeformationsObstructions.CechLiftGlobal
import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffTest

/-! # An actual matching test for Theorem 12.5 -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite
universe u v w t
variable {I : Type u} [LinearOrder I] {X : Type v} (U : I → Set X)
variable {U} {M : Coeff.{u,v,w} U}

namespace Test

/-- The constant lift presheaf on the repeated one-point cover. -/
def integerLifts : Lifts.{0,0,0,0} integers where
  P := (Functor.const _).obj ℤ
  torsor _ := inferInstanceAs (AddTorsor ℤ ℤ)
  empty A h := by
    have a : () ∈ A.val := by
      obtain ⟨A,S,_,rfl⟩ := A
      exact Set.mem_iInter₂.mpr fun _ _ => trivial
    rw [h] at a
    exact a.elim
  compatible _ _ _ := rfl

/-- Restrict the same integer from the covered point to each member. -/
def globalValue (_ : Region repeatedCover) (x : ℤ) : ℤ := x

/-- A literal global restriction with identities as all transition maps. -/
def glueMap := integerLifts.matching globalValue (fun _ _ => rfl)

/-- The two different choices fail strict matching. -/
theorem incompatible : ¬integerLifts.Matches choices := by
  intro h
  have e := h (OrderIso.refl (Fin 2)).toOrderEmbedding
  change ((↑(1 : Fin 2).val : ℤ) = ↑(0 : Fin 2).val) at e
  exact (by decide : ¬ ((↑(1 : Fin 2).val : ℤ) = ↑(0 : Fin 2).val)) e

/-- Every matching family on the repeated cover comes from exactly one integer. -/
theorem strict : Function.Bijective glueMap := by
  let s : Simplex (Fin 2) 1 := (OrderIso.refl (Fin 2)).toOrderEmbedding
  constructor
  · intro x y h
    exact congrFun (congrArg Subtype.val h) (face s 1)
  · rintro ⟨p,h⟩
    refine ⟨p (face s 1),Subtype.ext (funext fun t => ?_)⟩
    change (show ℤ from p (face s 1)) = (show ℤ from p t)
    have eq : t = face s 0 ∨ t = face s 1 := by
      have e : t 0 = 1 ∨ t 0 = 0 := by omega
      exact e.imp (fun a => RelEmbedding.ext fun i => by
        rw [show i = 0 from by omega]; exact a) (fun a => RelEmbedding.ext fun i => by
        rw [show i = 0 from by omega]; exact a)
    rcases eq with rfl|rfl
    · exact (h s).symm
    · rfl

/-- The incompatible choices still have zero specified class. -/
theorem corrected : integerLifts.obstruction choices = 0 := by
  rw [← integerLifts.compute]
  exact (integerLifts.specified_zero globalValue (fun _ _ => rfl) strict).mpr ⟨0⟩

end Test

end SHIGURE.Cech
