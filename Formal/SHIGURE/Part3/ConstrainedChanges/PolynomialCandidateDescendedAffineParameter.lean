import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateDescendedAffineVertex
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterDescent

/-! # The retained global parameter in the actual affine counit frame -/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointLocal
open RealizationFamilies

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) {Y : Scheme.{u}} (r : cover.I₀) (f : Y ⟶ cover.X r)
    (p : P.Parameter)

local notation "w" => P.parameterVertex p
local notation "s" => P.parameterSort p

/-- The actual global parameter restricted to the chosen affine test, with
its original two standard comparisons of the rank-one source. -/
def affineTestDescendedParameter : Marked.freeModuleSheaf Y 1 ⟶
    (D.affineTestDescendedModel r f w).str.carrier s :=
  (freeModuleSheafPullbackIso f 1).inv ≫ (Scheme.Modules.pullback f).map
    ((freeModuleSheafPullbackIso (cover.f r) 1).inv ≫
      (Scheme.Modules.pullback (cover.f r)).map (D.originalDescendedParameter p))

/-- Cancel compatible frame isomorphisms to express the descended parameter of Theorem 8.6 in the
original coordinates. -/
private theorem frameInv_paste {C : Type*} [Category* C] {A B U : C}
    (a : U ≅ A) (b : U ≅ B) (c : A ≅ B) (frames : a ≪≫ c = b) :
    c.hom ≫ b.inv = a.inv := by
  rw [← frames, Iso.trans_inv, Iso.hom_inv_id_assoc]

/-- Paste the local parameter equation after pullback with the frame equation to recover the chart
column in Theorem 8.6. -/
private theorem parameterFrameRead {C C' : Type*} [Category* C] [Category* C']
    (F : C ⥤ C') {U A B : C} {U' B' V : C'}
    (l : U' ⟶ F.obj U) (p : U ⟶ A) (c : A ⟶ B) (x : U ⟶ B)
    (d : F.obj B ⟶ B') (a : B' ⟶ V) (b : F.obj B ⟶ V)
    (read : p ≫ c = x) (frame : d ≫ a = b) :
    (l ≫ F.map p) ≫ ((F.map c ≫ d) ≫ a) = l ≫ F.map x ≫ b := by
  calc
    _ = l ≫ (F.map p ≫ F.map c) ≫ d ≫ a := by simp only [Category.assoc]
    _ = l ≫ F.map (p ≫ c) ≫ d ≫ a := by rw [F.map_comp]
    _ = l ≫ F.map x ≫ d ≫ a := by rw [read]
    _ = _ := by rw [frame]

/-- Transport through the actual C2 counit frame reads the parameter in
exactly its original further-pulled local frame. -/
private theorem affineTestParameter_normalized :
    D.affineTestDescendedParameter r f p ≫ (D.affineTestFrame r f w s).inv =
      (freeModuleSheafPullbackIso f 1).inv ≫ (Scheme.Modules.pullback f).map (D.parameter p r) ≫
        (canonicalPulledFrame (P.rank w) (D.model r w).str.carrier (D.frame r w) f s).inv := by
  let chart := (cover.X r).toSpecΓ
  let A := Realization.model (D.chartNativeData r) w
  let E := Scheme.Modules.pullback f
  let before := canonicalPulledFrame (P.rank w) (D.model r w).str.carrier (D.frame r w) f s
  let after := D.affineTestOriginalFrame r f w s
  let comp := (Scheme.Modules.pullbackComp f chart).app (A.str.carrier s)
  let c := D.parameterVertexCounit p r
  let l := (freeModuleSheafPullbackIso f 1).inv
  let m := (freeModuleSheafPullbackIso (cover.f r) 1).inv ≫
    (Scheme.Modules.pullback (cover.f r)).map (D.originalDescendedParameter p)
  have frames : before ≪≫ comp = after :=
    PolynomialCandidatePairwiseFrames.pulledFrame_comp (P.rank w) A.str.carrier
      (Realization.frame (D.chartNativeData r) w) chart f s
  have compRead : comp.hom ≫ after.inv = before.inv := frameInv_paste before after comp frames
  have localCounit : (D.localModelIso r w).hom.onSort s = c.hom :=
    polynomialDescendedLocalModelIso_onSort (P.equation w) (P.rank w) (P.degree w).toSheaf
      cover (D.vertexData w) r s
  have counit : (D.affineTestCounit r f w).hom.onSort s = E.map c.hom ≫ comp.hom :=
    (D.affineTestCounit_hom_onSort r f w s).trans
      (congrArg (fun g => E.map g ≫ comp.hom) localCounit)
  have frameRead : (D.affineTestFrame r f w s).inv = (E.map c.hom ≫ comp.hom) ≫ after.inv :=
    (D.affineTestFrame_inv r f w s).trans (congrArg (fun g => g ≫ after.inv) counit)
  have localRead : m ≫ c.hom = D.parameter p r := by
    change ((freeModuleSheafPullbackIso (cover.f r) 1).inv ≫
      (Scheme.Modules.pullback (cover.f r)).map (D.originalDescendedParameter p)) ≫ c.hom = D.parameter p r
    rw [Category.assoc]
    exact D.originalDescendedParameter_recovers p r
  change (l ≫ E.map m) ≫ (D.affineTestFrame r f w s).inv = l ≫ E.map (D.parameter p r) ≫ before.inv
  rw [frameRead]
  exact parameterFrameRead E l m c.hom (D.parameter p r) comp.hom after.inv before.inv localRead compRead

/-- Each coordinate read from the actual restricted global parameter in the
actual descended vertex frame is its original affine coefficient restriction. -/
theorem affineTestParameter_recovers (j : Fin (P.rank w s)) :
    freeChartLinearMapMatrixEquiv (Iso.refl _) (D.affineTestFrame r f w s)
      (D.affineTestDescendedParameter r f p) j 0 =
      f.appTop.hom ((D.chartNativeData r).parameters p j) := by
  rw [freeChartLinearMapMatrixEquiv_apply, Iso.refl_hom,
    Category.id_comp (D.affineTestDescendedParameter r f p ≫ (D.affineTestFrame r f w s).inv),
    D.affineTestParameter_normalized r f p]
  exact congrFun (congrFun (D.parameter_pullback_matrix p r f) j) 0

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
