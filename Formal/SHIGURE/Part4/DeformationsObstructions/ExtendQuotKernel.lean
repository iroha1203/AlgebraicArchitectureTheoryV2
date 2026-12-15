import Formal.SHIGURE.Part4.DeformationsObstructions.ExtendQuotBase

/-!
# Kernel comparison for flat base change in Theorem 12.9

The two short exact sequences present the left terms as kernels of
the right arrows. Using those presentations directly keeps the given
inclusions in the comparison square.
-/

noncomputable section
namespace SHIGURE.LawIntersection
open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category* C] [Abelian C] {T U : ShortComplex C}
  (hT : T.ShortExact) (hU : U.ShortExact)
  (e : T.X₂ ≅ U.X₂) (f : T.X₃ ≅ U.X₃) (w : e.hom ≫ U.g = T.g ≫ f.hom)

/-- The isomorphism of kernels induced by the comparison of the two quotient maps. -/
def leftIso : T.X₁ ≅ U.X₁ :=
  KernelFork.mapIsoOfIsLimit hT.fIsKernel hU.fIsKernel (Arrow.isoMk' T.g U.g e f w)

/-- The comparison `leftIso` intertwines the inclusions in the short exact sequences. -/
theorem leftIso_comm : (leftIso hT hU e f w).hom ≫ U.f = T.f ≫ e.hom :=
  KernelFork.mapOfIsLimit_ι (KernelFork.ofι T.f T.zero) hU.fIsKernel
    (Arrow.isoMk' T.g U.g e f w).hom

end SHIGURE.LawIntersection
