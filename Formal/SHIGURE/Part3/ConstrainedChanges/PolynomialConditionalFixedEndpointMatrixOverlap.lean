import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFixedEndpointMatrixForward
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFixedEndpointMatrixConverse

/-! # The original endpoint matrix condition on the actual geometric overlaps -/

universe u v

noncomputable section

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeDescent RealizationFamilies SemanticChanges

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
  (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
  (d : SheafPolynomialDegreeBounds sig) {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
  {U : Theory.{u}} [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
  {fixedRank : U.signature.SortType → ℕ} {fixedBounds : SheafPolynomialDegreeBounds U.signature}
  (F : SheafPolynomialModel X U fixedRank fixedBounds)
  (a : Interpretation (equationTheory E) U)
  (L : ∀ i, SheafPolynomialEndpointIso a (D.obj i) (F.pullback (cover.f i)))
  (source : ∀ i s, Marked.freeModuleSheaf (cover.X i) (rank s) ≅ (D.obj i).str.carrier s)
  (target : ∀ i s, Marked.freeModuleSheaf (cover.X i) (fixedRank s) ≅
    (F.pullback (cover.f i)).str.carrier s)

/-- The actual rectangular matrix identity is equivalent to the original
transition square on each of the two genuine overlap legs. -/
theorem polynomialFixedEndpointMatrixCompatible_iff :
    PolynomialFixedEndpointMatrixCompatible E rank d cover D F a L source target ↔
      PolynomialFixedEndpointPairwiseCompatible E rank d cover D F a L :=
  ⟨polynomialFixedEndpointPairwise_of_matrix E rank d cover D F a L source target,
    polynomialFixedEndpointMatrix_of_pairwise E rank d cover D F a L source target⟩

end SHIGURE.PolynomialRealizations
