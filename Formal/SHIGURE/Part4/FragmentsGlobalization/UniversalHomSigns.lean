import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalHom
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionPairTest

/-! # The two negative signs in the Hom differential

Proposition 13.7(4). Use the standard Hom differential on a degree-zero cochain.
The input differential is the signed map from the conormal basis.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory CategoryTheory.Limits Dyadic CochainComplex HomComplex
namespace ProductHom
variable (R : Type) [CommRing R] [Module R ℤ]

open Exhaustion.Equations Exhaustion.Equations.Protocol

/-- The differential of Hom is negative precomposition with the signed
relation map. The resulting sequence is the positive right hand side. -/
theorem differential (x : (dual R).X 0) :
    relations R ((dual R).d 0 1 x) = global (rows ℤ) (changes R x) := by
  obtain ⟨f,rfl⟩ := (Cochain.toSingleEquiv (K := K R) (X := ModuleCat.of R ℤ)
    (p := 0) (n := 0) (q := 0) rfl).symm.surjective x
  change relations R (δ 0 1 (Cochain.toSingleMk f (n := 0) rfl)) =
    global (rows ℤ) (changes R (Cochain.toSingleMk f (n := 0) rfl))
  rw [Cochain.δ_toSingleMk _ _ _ (-1) (by decide),Int.negOnePow_one,Units.neg_smul,one_smul,
    map_neg,relations_single,changes_single,K_d]
  funext n
  rw [Pi.neg_apply,Exhaustion.Equations.Protocol.equation]
  simp [entries_apply,relation,two_smul,two_mul]

end ProductHom

end SHIGURE.Universal
