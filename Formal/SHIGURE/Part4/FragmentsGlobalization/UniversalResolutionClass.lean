import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalTransport
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalHomBase
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalAgreement

/-! # The same representative for the extension and the full cotangent obstruction

Proposition 13.7(4). The main comparison uses arbitrary integer data. The signed
chain calculation and the comparison from Appendix C.1 must send
the specified class to the same element of the extension group.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory Dyadic
namespace Resolution

open CochainComplex HomComplex

/-- The precomposition actually used to pull the cocycle back to K. -/
def transported (a : ℕ → ℤ) : (ProductHom.model ℤ).X 1 :=
  (Cochain.ofHom iso.hom).comp (cocycle a) (zero_add 1)

/-- Both constructions give the same actual cochain over the point. -/
theorem same_cochain (a : ℕ → ℤ) :
    ProductHom.comparison.hom.f 1 (ProductHom.representative a) = transported a :=
  (ProductHom.comparison_apply a).trans (unchanged a).symm

/-- The functional obtained by transport gives the class of the primitive extension. -/
theorem extension_class (a : ℕ → ℤ) :
    ExtComparison.classOf (ProductHom.relations ℤ (transported a)) =
      (Dyadic.Extension.short_exact a).extClass := by
  rw [transported,unchanged,ProductHom.cochain_apply,ExtComparison.class_eq]

/-- The full comparison and the computation by the signed chain isomorphism agree. -/
theorem full_class (a : ℕ → ℤ) :
    agreement a (Cotangent.specifiedExt family origin (reduce a) (onto a)) =
      ExtComparison.classOf (ProductHom.relations ℤ (transported a)) :=
  (agrees a).trans (extension_class a).symm

end Resolution

end SHIGURE.Universal
