import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativePullbackSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeFixedCoefficientNormalization

/-! # The actual compositor on a single polynomial model

## Implementation notes

Read the total comparison in the original model fiber. The
theory component stays the identity, including for mixed diagrams.
-/

universe u d hd j hj c hc
noncomputable section

namespace SHIGURE.ConstrainedChanges

open AlgebraicGeometry CategoryTheory Opposite PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates Pseudofunctor.CoGrothendieck
open FinitePolynomialEndpointAbsolute NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- The two successive maps of Theorem 8.6 as total functors
before specializing the theory family. -/
def literalPair
    {D : Type d} [Category.{hd} D] {J : Type j} [Category.{hj} J]
    (G : CoefficientTheoryFamily.{d,j,hd,hj,hc,c} D J) {R S U : D}
    (f : R ⟶ S) (g : S ⟶ U) :
    totalCoefficientMap G f ⋙ totalCoefficientMap G g ≅ totalCoefficientMap G (f ≫ g) :=
  (Cat.Hom.toNatIso ((totalCoefficientFamily G).mapComp f.toLoc g.toLoc)).symm

/-- For a literal composite in Theorem 8.6, normalization in the
total coefficient family introduces no extra equality transport. -/
private theorem literalPair_hom
    {D : Type d} [Category.{hd} D] {J : Type j} [Category.{hj} J]
    (G : CoefficientTheoryFamily.{d,j,hd,hj,hc,c} D J) {R S U : D}
    (f : R ⟶ S) (g : S ⟶ U) (a : TotalCategory (G.obj ⟨R⟩))
    {e : G.coefficientChange f a.base ⋙ G.coefficientChange g a.base ≅
      G.coefficientChange (f ≫ g) a.base}
    (he : G.coefficientComposition f g a.base = e)
    (c : totalCoefficientMap G f ⋙ totalCoefficientMap G g ≅ totalCoefficientMap G (f ≫ g))
    (hc : c = literalPair G f g) :
    c.hom.app a =
      (ι (G.obj ⟨U⟩) a.base).map (e.hom.app a.fiber) := by
  subst c
  subst e
  have h := normalizedTotalCoefficientIso_hom_inclusion G f g (f ≫ g) rfl a
  simpa only [literalPair, normalizedTotalCoefficientIso, eqToIso_refl, Iso.trans_refl,
    Iso.app_hom, eqToHom_refl, Category.comp_id] using h

/-- The native scheme coefficient family of Proposition 7.9. -/
private abbrev poly := LocallyFreePolynomialModels.schemeCoefficientFamily

variable {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)

/-- The compositor of Theorem 8.6 acts by the original
locally free model comparison of Proposition 7.9. -/
theorem nativePullbackPair_hom (a : TotalCategory (sheafPolynomialDiagramSemantics X)) :
    (nativePullbackPair f g).hom.app a =
      (ι (sheafPolynomialDiagramSemantics Z) a.base).map
        ((LocallyFreePolynomialModels.pullbackComp (T := a.base.obj) f g).hom.app a.fiber) := by
  exact literalPair_hom poly f.op g.op a
    (LocallyFreePolynomialModels.schemeCoefficientFamily_coefficientComposition f.op g.op a.base)
    (nativePullbackPair f g) rfl

end SHIGURE.ConstrainedChanges
