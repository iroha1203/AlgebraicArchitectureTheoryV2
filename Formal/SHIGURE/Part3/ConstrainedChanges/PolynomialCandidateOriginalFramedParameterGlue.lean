import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalFramedAtlas
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedParameterGlue

/-! # Original retained parameters give compatible sections in Theorem 8.6

## Implementation notes

The original parameter is a map out of the free line. First compare its
pullbacks using canonical transitions, then change the source to the
standard free line on each member. This works on all tests of Proposition 7.9
without choosing coordinates or imposing a separate overlap test on the input.
-/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise

/-- Transfer the canonical parameter square to the local source frames. -/
private theorem reframeParameterSquare {C : Type*} [Category* C]
    {A B A' B' M N : C} (e : A ≅ A') (f : B ≅ B')
    (p : A ⟶ M) (q : B ⟶ N) (σ : A ⟶ B) (τ : A' ⟶ B') (δ : M ⟶ N)
    (frame : e.hom ≫ τ = σ ≫ f.hom) (square : p ≫ δ = σ ≫ q) :
    (e.inv ≫ p) ≫ δ = τ ≫ f.inv ≫ q := by
  apply (cancel_epi e.hom).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc e.hom τ, frame, Category.assoc, Iso.hom_inv_id_assoc]
  exact square

/-- Parameter descent lemma for Theorem 8.6. Restricting one global map from the free rank-one sheaf
supplies compatible local maps for the carrier descent data. -/
theorem actualParameter_compatible {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    (M : SheafPolynomialModel X T rank d) (s : T.signature.SortType)
    (H : Marked.freeModuleSheaf X 1 ⟶ M.str.carrier s) :
    ParameterDatumCompatible cover (polynomialCarrierDescentData T rank d cover
      ((fppfPolynomialComparison T rank d cover).obj M) s)
      (fun r => (freeModuleSheafPullbackIso (cover.f r) 1).inv ≫
        (Scheme.Modules.pullback (cover.f r)).map H) := by
  intro Y q i j a b ha hb
  let F := Scheme.Modules.pullback a
  let G := Scheme.Modules.pullback b
  let D := (fppfPolynomialComparison T rank d cover).obj M
  have target := (polynomialCarrierDescentData_hom T rank d cover D q a b ha hb s).trans
    (polynomialComparison_hom_onSort T rank d cover M q a b ha hb s)
  let left := F.map ((Scheme.Modules.pullback (cover.f i)).map H)
  let right := G.map ((Scheme.Modules.pullback (cover.f j)).map H)
  have square := (congrArg (fun h => left ≫ h) target).trans
    (actualCoverModuleMap_comm cover (freeModuleSheaf_quasiCoherent X 1)
      (M.carrierRank s).1.quasiCoherent H q a b ha hb)
  have h := reframeParameterSquare
    (F.mapIso (freeModuleSheafPullbackIso (cover.f i) 1))
    (G.mapIso (freeModuleSheafPullbackIso (cover.f j) 1))
    left right _ _ _ (freeParameterCanonical_comm cover q a b ha hb) square
  simpa only [Functor.map_comp, Functor.mapIso_inv] using h

namespace IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (law : A.OriginalRelations) (U : Scheme.AffineOpenCover.{u,u} T.left)
    (tests : ∀ r, A.OriginalAffineTest (U.f r)) (p : P.Parameter)

/-- The atlas read from the original diagram of Definition 8.5 satisfies
the overlap hypothesis of `FramedNativeAtlas.gluedParameter` in its given frames. -/
theorem originalFramedAtlas_parameter_compatible :
    ParameterDatumCompatible (affineAtlasCover U)
      (polynomialCarrierDescentData (P.theory (P.parameterVertex p))
        (P.rank (P.parameterVertex p)) (P.degree (P.parameterVertex p)).toSheaf
        (affineAtlasCover U) ((A.originalFramedAtlas law U tests).native.vertex (P.parameterVertex p))
        (P.parameterSort p))
      (fun r => (A.originalFramedAtlas law U tests).param r p) :=
  actualParameter_compatible (affineAtlasCover U) (A.model (P.parameterVertex p))
    (P.parameterSort p) (A.parameter p)

end IndependentMarkedDiagram
end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
