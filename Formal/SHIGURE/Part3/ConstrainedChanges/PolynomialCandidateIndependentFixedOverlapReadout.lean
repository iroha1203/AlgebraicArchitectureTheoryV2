import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentFixedOverlap
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartModuleComposition

/-! # The fixed GL on each overlap is the pullback of its original chart matrix -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL PolynomialCandidateComparisonFrames

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    {Y : Scheme.{u}} {q : Y ⟶ T.left}

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

/-- The actual named fixed GL on the affine chart before Gamma-Spec
normalization. -/
noncomputable def affineFixedSectionGL (r : A.affineCover.I₀) (f : P.FixedBlock)
    (s : (P.fixedSignature f).SortType) :=
  framedCarrierIsoEquiv (fixedSourceFrameOn (A.affineCover.f r) f s)
    (rankFrame (P.fixedRanks f s) (A.affineFrame r (P.fixedVertex f) ((P.fixedNames f).val.onSort s)))
    ((A.affineFixedMark r f).onSort s)

/-- The original chart GL is precisely the Gamma-Spec normalized full
section matrix, including its inverse. -/
theorem affineFixedIdentificationMatrices_sectionGL (r : A.affineCover.I₀) (f : P.FixedBlock)
    (s : (P.fixedSignature f).SortType) :
    (A.affineFixedIdentificationMatrices r f).matrices s =
      Matrix.GeneralLinearGroup.map (Scheme.ΓSpecIso (A.affineCover.X r)).commRingCatIsoToRingEquiv.toRingHom
        (A.affineFixedSectionGL r f s) := rfl

/-- The GL read on the common test is the entrywise pullback of the same
fixed mark read on the chart. Both original carrier composition comparisons
are used before reading the matrix. -/
theorem chartFixedGLOn_pullback (a : A.AffineChartLeg q) (f : P.FixedBlock)
    (s : (P.fixedSignature f).SortType) :
    A.chartFixedGLOn a f s = Matrix.GeneralLinearGroup.map a.hom.appTop.hom (A.affineFixedSectionGL a.index f s) := by
  let g := A.affineCover.f a.index
  let x := A.affineFrame a.index (P.fixedVertex f) ((P.fixedNames f).val.onSort s)
  let A₀ := (originalFixedSource P T f).str.carrier s
  let B₀ := (A.model (P.fixedVertex f)).str.carrier ((P.fixedNames f).val.onSort s)
  let c : A₀ ≅ B₀ := (A.fixedMark f).onSort s
  let m := P.fixedRanks f s
  let p := fixedSourceFrameOn g f s
  let j := moduleCompositionIso g a.hom q a.over A₀
  let l := moduleCompositionIso g a.hom q a.over B₀
  let F := Scheme.Modules.pullback a.hom
  let cg := (Scheme.Modules.pullback g).mapIso c
  let cq := (Scheme.Modules.pullback q).mapIso c
  have source : pullFreeFrame a.hom p ≪≫ j = fixedSourceFrameOn q f s :=
    pullFreeFrame_composition g a.hom a.over (originalFixedFrame (P := P) (T := T) f s)
  have target : pullFreeFrame a.hom (rankFrame m x) ≪≫ l = A.fixedTargetFrameOn a f s := by
    rw [pullFrame_rankFrame]
    unfold fixedTargetFrameOn chartFrameOn rankFrame
    exact Iso.trans_assoc _ _ _
  have mark : F.mapIso cg ≪≫ l = j ≪≫ cq :=
    moduleCompositionIso_mapIso g a.hom a.over c
  have whole : A.chartFixedGLOn a f s =
      framedCarrierIsoEquiv (pullFreeFrame a.hom p) (pullFreeFrame a.hom (rankFrame m x))
        (F.mapIso cg) := by
    unfold chartFixedGLOn
    rw [← source, ← target]
    change framedCarrierIsoEquiv (pullFreeFrame a.hom p ≪≫ j)
      (pullFreeFrame a.hom (rankFrame m x) ≪≫ l) cq = _
    calc
      _ = framedCarrierIsoEquiv (pullFreeFrame a.hom p)
          (pullFreeFrame a.hom (rankFrame m x) ≪≫ l) (j ≪≫ cq) := by
        let E := RealizationFamilies.Quotient.freeSheafAutomorphismMulEquiv Y (P.fixedRank f s)
        change E ((pullFreeFrame a.hom p ≪≫ j) ≪≫ cq ≪≫ (pullFreeFrame a.hom (rankFrame m x) ≪≫ l).symm) =
          E (pullFreeFrame a.hom p ≪≫ (j ≪≫ cq) ≪≫ (pullFreeFrame a.hom (rankFrame m x) ≪≫ l).symm)
        apply congrArg E
        apply Iso.ext
        simp only [Iso.trans_hom, Category.assoc]
      _ = _ := by
        rw [← mark, framedCarrierIsoEquiv_postcomp]
  exact whole.trans (framedCarrierIsoEquiv_pullback p (rankFrame m x) a.hom cg)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
