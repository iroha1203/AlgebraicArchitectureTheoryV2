import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagram
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentMarkedDiagram
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitAffineAtlas
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafPullback

/-! # Arithmetic Laws on marked diagrams and their affine charts

## Implementation notes

Test the Laws of Definition 6.1 on the vertex models of Definition 8.5.
Defining satisfaction through chart coefficients would require a frame
for every sort. The sheaf formulation applies to arbitrary affine tests,
and the pulled scalar map gives the coefficients for any later choice of
frame. Proposition 7.9 supplies descent separately for each output sort.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndependent

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k} (L : DiagramLaws P)
  {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)

/-- Every named Law holds on its original vertex model over the base. -/
def SheafHolds : Prop :=
  ∀ v i, (A.model v).str.SatisfiesLaw (specGlobalHom T.hom).hom (L.law v i).2.2

/-- Test the pulled models with the scalar map induced by the given affine test. -/
def PulledHolds {R : Type u} [CommRing R] (q : Spec (.of R) ⟶ T.left) : Prop :=
  ∀ v i, ((A.model v).pullback q).str.SatisfiesLaw
    (q.appTop.hom.comp (specGlobalHom T.hom).hom) (L.law v i).2.2

/-- Every affine test preserves `SheafHolds` by composition of test morphisms. -/
theorem pulledHolds_of_sheafHolds {R : Type u} [CommRing R] (q : Spec (.of R) ⟶ T.left)
    (h : L.SheafHolds A) : L.PulledHolds A q := by
  intro v i
  exact ((A.model v).str.satisfiesLaw_pullback_iff (specGlobalHom T.hom).hom q
    (L.law v i).2.2).mpr fun Y g => h v i Y (g ≫ q)

/-- Any affine open atlas detects `SheafHolds` on the original diagram. -/
theorem sheafHolds_iff_atlas (U : Scheme.AffineOpenCover.{u,u} T.left) :
    L.SheafHolds A ↔ ∀ r, L.PulledHolds A (U.f r) := by
  refine ⟨fun h r => L.pulledHolds_of_sheafHolds A (U.f r) h, ?_⟩
  intro h v i
  exact ((A.model v).str.satisfiesLaw_iff_cover (specGlobalHom T.hom).hom
    (affineAtlasCover U) (L.law v i).2.2
    ((A.model v).carrierRank (L.law v i).2.1).1.quasiCoherent).mpr fun r => h r v i

end SHIGURE.ConstrainedChanges.DiagramLaws
