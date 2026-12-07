import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateGlobalPointVertexModels
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialDescentCarrierComparison
import Formal.SHIGURE.Part2.Schemes.FppfPairwiseModuleDescent
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverlapPullHomCarrier

/-! # Original polynomial diagram comparisons on the actual cover -/

section

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

/-- Each carrier transition of the descent datum generated from original
pairwise maps is the module pullback of that pairwise map on the given test. -/
theorem pairwisePolynomialCarrierTransition
    {X Y : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (V : Theory.{u}) [IsEmpty V.signature.Rel] [IsEmpty V.signature.Partial]
    (rank : V.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds V.signature)
    (D : PairwiseDescentData (C := Scheme.{u}) (X := X) (ι := cover.I₀) (U := cover.X)
      (sheafPolynomialModelsPseudofunctor V rank d) cover.f)
    (q : Y ⟶ X) {r l : cover.I₀} (a : Y ⟶ cover.X r) (b : Y ⟶ cover.X l)
    (ha : a ≫ cover.f r = q) (hb : b ≫ cover.f l = q) (s : V.signature.SortType) :
    ((polynomialCarrierDescentData V rank d cover D.toDescentData s).hom q a b ha hb).hom =
      let g := pullback.lift a b (ha.trans hb.symm)
      ((Scheme.Modules.pullbackComp g (pullback.fst (cover.f r) (cover.f l)) ≪≫
        Scheme.Modules.pullbackCongr (pullback.lift_fst _ _ _)).app
          ((D.obj r).str.carrier s)).inv ≫
        (Scheme.Modules.pullback g).map ((D.overlap r l).hom.onSort s) ≫
        ((Scheme.Modules.pullbackComp g (pullback.snd (cover.f r) (cover.f l)) ≪≫
          Scheme.Modules.pullbackCongr (pullback.lift_snd _ _ _)).app
            ((D.obj l).str.carrier s)).hom := by
  rw [polynomialCarrierDescentData_hom V rank d cover D.toDescentData q a b ha hb s,
    D.toDescentData_hom q a b ha hb]
  exact pullHom_carrier (V := V) (rank := rank) (d := d)
    (D.obj r) (D.obj l) (D.overlap r l).hom (pullback.lift a b (ha.trans hb.symm))
    a b (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) s

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap

end

end

section

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointOverlap

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
  (D : RawPairwiseGL P T cover)

/-- The actual original carrier transition on any test is the pullback
of the same original geometric overlap arrow through the prescribed lift. -/
theorem testCarrierTransition {Y : Scheme.{u}} (q : Y ⟶ T.left) {r l : cover.I₀}
    (a : Y ⟶ cover.X r) (b : Y ⟶ cover.X l) (ha : a ≫ cover.f r = q)
    (hb : b ≫ cover.f l = q) (v : P.shape.Vertex) (s : (P.signature v).SortType) :
    ((polynomialCarrierDescentData (P.theory v) (P.rank v) (P.degree v).toSheaf
      cover (D.vertexData v) s).hom q a b ha hb).hom =
      let g := pullback.lift a b (ha.trans hb.symm)
      ((Scheme.Modules.pullbackComp g (pullback.fst (cover.f r) (cover.f l)) ≪≫
        Scheme.Modules.pullbackCongr (pullback.lift_fst _ _ _)).app
          ((D.model r v).str.carrier s)).inv ≫
        (Scheme.Modules.pullback g).map ((D.overlap r l v).hom.onSort s) ≫
        ((Scheme.Modules.pullbackComp g (pullback.snd (cover.f r) (cover.f l)) ≪≫
          Scheme.Modules.pullbackCongr (pullback.lift_snd _ _ _)).app
            ((D.model l v).str.carrier s)).hom :=
  pairwisePolynomialCarrierTransition cover (P.theory v) (P.rank v) (P.degree v).toSheaf
    (D.pairwise v) q a b ha hb s

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

end

end
