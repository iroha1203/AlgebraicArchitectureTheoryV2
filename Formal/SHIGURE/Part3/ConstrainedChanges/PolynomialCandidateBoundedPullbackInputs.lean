import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeDescent
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialChangePullback

/-! # Actual pulled generator and endpoint objects -/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
open AlgebraicGeometry CategoryTheory SchemeDescent Opposite PolynomialRealizations
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open SemanticChanges SemanticChanges.CompletionCandidates
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section BoundedPullback
variable {X Y : Scheme.{u}} (f : Y ⟶ X)
    {S : PolynomialTheory.{u}} {m : S.obj.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.obj.signature}
    (A : SheafPolynomialModel X S.obj m d)

/-- Pullback of the given bounded actual model, in its fixed native fiber. -/
def boundedPullbackFiberIso :
    (LocallyFreePolynomialModels.ofBounded A).pullback f ≅
      LocallyFreePolynomialModels.ofBounded (A.pullback f) :=
  eqToIso (LocallyFreePolynomialModels.pullback_ofBounded (T := S.obj) f A)

/-- The native total comparison uses the same fixed theory and the original
bounded pullback equality on its two actual models. -/
def boundedPullbackVertexIso :
    (nativePolynomialPullback f).obj
      (⟨S, LocallyFreePolynomialModels.ofBounded A⟩ : TotalCategory (sheafPolynomialDiagramSemantics X)) ≅
        (⟨S, LocallyFreePolynomialModels.ofBounded (A.pullback f)⟩ :
          TotalCategory (sheafPolynomialDiagramSemantics Y)) :=
  (sheafPolynomialFixedInclusion Y S).mapIso (boundedPullbackFiberIso (S := S) f A)

/-- The pulled comparison forward map is the identity on the original pulled carrier. -/
theorem boundedPullbackFiberIso_hom (s : S.obj.signature.SortType) :
    (boundedPullbackFiberIso (S := S) f A).hom.onSort s =
      𝟙 ((A.pullback f).str.carrier s) := by
  simp only [boundedPullbackFiberIso, eqToIso.hom, eqToHom_refl, LocallyFreePolynomialModels.id_onSort]
  rfl

/-- The pulled comparison inverse is the identity on the original pulled carrier. -/
theorem boundedPullbackFiberIso_inv (s : S.obj.signature.SortType) :
    (boundedPullbackFiberIso (S := S) f A).inv.onSort s =
      𝟙 ((A.pullback f).str.carrier s) := by
  simp only [boundedPullbackFiberIso, eqToIso.inv, eqToHom_refl, LocallyFreePolynomialModels.id_onSort]
  rfl

end BoundedPullback

/-- The bounded pulled generator is the original H on its two pulled bounded
models, in the same total row as the original bounded generator. -/
def boundedPulledGenerator {X Y : Scheme.{u}} (f : Y ⟶ X)
    {S T : PolynomialTheory.{u}}
    {m : S.obj.signature.SortType → ℕ} {n : T.obj.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.obj.signature}
    {e : SheafPolynomialDegreeBounds T.obj.signature}
    (i : Interpretation S.obj T.obj)
    (A : SheafPolynomialModel X S.obj m d) (B : SheafPolynomialModel X T.obj n e)
    (H : SheafPolynomialChange i A B) :
    (⟨S, LocallyFreePolynomialModels.ofBounded (A.pullback f)⟩ :
      TotalCategory (sheafPolynomialDiagramSemantics Y)) ⟶
      ⟨T, LocallyFreePolynomialModels.ofBounded (B.pullback f)⟩ :=
  boundedSheafPolynomialPrimitiveEdge (S := S) (T := T) i
    (A.pullback f) (B.pullback f) (H.pullback f)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
