import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawOld
import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawNew
import Formal.SHIGURE.Part4.HomologicalFoundations.LowExtQuotient

/-! # The two first Ext groups in Proposition 12.23 -/

noncomputable section
namespace SHIGURE.AxisLaw
universe u v w t r z
open scoped Polynomial
variable (k : Type) [Field k]

/-- In the small-module convention of Lemma C.1 the full first Ext at
the original origin retains the additive group of the residue field. -/
def oldExt :
    letI := (old k).toAlgebra
    Cotangent.extGroup (CommAlgCat.of k (Plane k)) (ModuleCat.of (Plane k) k) 1 ≃+ k :=
  letI := (old k).toAlgebra
  (Cotangent.extOne (CommAlgCat.of k (Plane k)) (ModuleCat.of (Plane k) k)
    (node k)).trans (obstructionLine k).toAddEquiv

/-- The full first Ext at the new origin is trivial. -/
theorem new_ext_subsingleton :
    letI := (Polynomial.aeval (R := k) (0 : k)).toAlgebra
    Subsingleton (Cotangent.extGroup (CommAlgCat.of k k[X]) (ModuleCat.of k[X] k) 1) := by
  letI := (Polynomial.aeval (R := k) (0 : k)).toAlgebra
  letI := free_zero k
  exact (Cotangent.extOne (CommAlgCat.of k k[X]) (ModuleCat.of k[X] k)
    (free k)).injective.subsingleton

/-- Even a bijection of the underlying obstruction classes is impossible. -/
theorem different :
    letI := (old k).toAlgebra
    letI := (Polynomial.aeval (R := k) (0 : k)).toAlgebra
    IsEmpty (Cotangent.extGroup (CommAlgCat.of k (Plane k)) (ModuleCat.of (Plane k) k) 1 ≃
      Cotangent.extGroup (CommAlgCat.of k k[X]) (ModuleCat.of k[X] k) 1) := by
  letI := (old k).toAlgebra
  letI := (Polynomial.aeval (R := k) (0 : k)).toAlgebra
  letI := new_ext_subsingleton k
  exact ⟨fun e => not_subsingleton k
    (((oldExt k).symm.toEquiv.trans e).injective.subsingleton)⟩

end SHIGURE.AxisLaw
