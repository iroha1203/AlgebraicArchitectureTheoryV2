import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExtraTests
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeMarkedAtlasInputs
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitAtlasUnitDeclaration

/-! # Two frames for the same retained original section on D(3)

## Implementation notes

For Definition 8.5 use the retained state column of one nonlinear model.
Changing the shared parameter basis would lose the original chart. Changing
only the state basis gives two valid charts, and 4 − X distinguishes their
unit loci over the localization while leaving the global section unchanged.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies PolynomialRealizations MvPolynomial
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateComparisonFrames PolynomialCandidatePointPairwise.RawPairwiseGL
open ActualModelExamples SheafPolynomialQuadraticExamples SheafPolynomialTwoThreeDescentExamples
open RealizationFamilies.Quotient IndependentMarkedDiagram

/-- The sole coordinate tested here is an ordinary retained state column
of the actual nonlinear diagram. -/
abbrev ordinaryStateCoordinate : spec.Coordinate := .inr (.inr ⟨(), (0 : Fin 1)⟩)

/-- Test the original retained coordinate by the polynomial 4 − X. -/
abbrev ordinaryUnitSpec : PolynomialDiagramSpec ℤ :=
  spec.withUnitFamily Unit (fun _ => C 4 - X ordinaryStateCoordinate)

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

/-- The geometric original data precede both affine frames: the nonlinear
model, two separate original fixed reducts and the actual retained section. -/
def originalOrdinaryUnitDiagram : IndependentMarkedDiagram ordinaryUnitSpec integral where
  model _ := globalModel
  edge _ := (SheafPolynomialHom.id globalModel).toIdentityChange
  fixedMark f := FixedOverlapExample.diagram.fixedMark f
  sharedFrame _ s _ := FixedOverlapExample.baseFrame s
  sharedComm _ s _ := by
    change (FixedOverlapExample.baseFrame s).hom ≫ 𝟙 _ = (rankFrame rfl (FixedOverlapExample.baseFrame s)).hom
    simp only [rankFrame, eqToIso_refl, Iso.refl_trans, Category.comp_id]
  parameter _ := (FixedOverlapExample.baseFrame .state).hom

/-- Identify the one shared sort before changing the state basis. -/
private theorem original_shared_parameter (s : SortName)
    (h : IsOriginalSharedSort ordinaryUnitSpec () s) : s = .parameter := by
  rcases h with ⟨p, hp⟩ | ⟨p, hp⟩
  · rcases p with ⟨⟨⟨⟨⟩, ⟨⟩, ⟨⟩⟩, _⟩, ⟨t, ht⟩⟩
    exact hp.symm.trans (Set.mem_singleton_iff.mp ht)
  · rcases p with ⟨⟨⟨⟨⟩, ⟨⟩, ⟨⟩⟩, _⟩, ⟨t, ht⟩⟩
    exact hp.symm.trans (Set.mem_singleton_iff.mp ht)

/-- The original D(3) ring is the actual localization at 3. -/
abbrev OrdinaryThreeRing := Localization.Away (3 : ℤ)

/-- The comparison of frames is performed on the same actual chart. -/
abbrev ordinaryThreeMap : Spec (.of OrdinaryThreeRing) ⟶ integral.left := localMap (1 : Fin 2)

/-- Restrict the integral frame along the chosen member D(3). -/
private abbrev baseChartFrame (s : SortName) :=
  pullFreeFrame ordinaryThreeMap (FixedOverlapExample.baseFrame s)

/-- Realize the change of sign by a genuine free sheaf automorphism. -/
private abbrev signedFree (Y : Scheme) : Aut (Marked.freeModuleSheaf Y 1) :=
  (freeSheafAutomorphismMulEquiv Y 1).symm (-1)

/-- The negative frame changes only the ordinary state basis. The two
named fixed reducts, shared parameter and retained section are still
the same maps of the same actual global diagram. -/
def originalOrdinaryUnitTest (negative : Bool) :
    originalOrdinaryUnitDiagram.OriginalAffineTest ordinaryThreeMap where
  frame _ s := match s with
    | .state => if negative then (signedFree (Spec (.of OrdinaryThreeRing))).symm ≪≫
        baseChartFrame .state else baseChartFrame .state
    | .parameter => baseChartFrame .parameter
    | .value => baseChartFrame .value
  shared z s h := by
    cases z
    have atParameter := original_shared_parameter s h
    subst s
    rfl

/-- Read the sign in the rank-one matrix of the automorphism. -/
private theorem ordinary_signed_entry (Y : Scheme) :
    freeSheafLinearMapMatrixEquiv Y 1 1 (signedFree Y).hom (0 : Fin 1) (0 : Fin 1) = -1 := by
  let a := signedFree Y
  have entry := congrArg (fun G : Matrix.GeneralLinearGroup (Fin 1) Γ(Y, ⊤) => G.val 0 0)
    ((freeSheafAutomorphismMulEquiv Y 1).apply_symm_apply (-1))
  rw [freeSheafLinearMapMatrix_globalBasis]
  change freeSheafAutomorphismEquiv Y 1 a (0 : Fin 1) (0 : Fin 1) = -1
  change freeSheafAutomorphismEquiv Y 1 a (0 : Fin 1) (0 : Fin 1) =
    ((-1 : Matrix.GeneralLinearGroup (Fin 1) Γ(Y, ⊤)).val) 0 0 at entry
  simpa only [Units.val_neg, Units.val_one, Matrix.neg_apply, Matrix.one_apply, if_pos rfl] using entry

/-- Compute a retained column by comparing its source and target frames. -/
private theorem frame_entry {Y : Scheme} {M : Y.Modules}
    (a b : Marked.freeModuleSheaf Y 1 ≅ M) :
    freeChartLinearMapMatrixEquiv (Iso.refl _) b a.hom =
      freeSheafLinearMapMatrixEquiv Y 1 1 (a.hom ≫ b.inv) :=
  (freeChartLinearMapMatrixEquiv_apply (Iso.refl _) b a.hom).trans
    (congrArg (freeSheafLinearMapMatrixEquiv Y 1 1) (CategoryTheory.Category.id_comp (a.hom ≫ b.inv)))

/-- The retained coordinate reads +1 and −1 in the two actual frames. -/
theorem originalOrdinaryUnitTest_coordinate (negative : Bool) :
    (OriginalAffineTest.readout originalOrdinaryUnitDiagram (originalOrdinaryUnitTest negative)).coordinates
      ordinaryStateCoordinate = if negative then -1 else 1 := by
  let Y := Spec (.of OrdinaryThreeRing)
  let e := (Scheme.ΓSpecIso (.of OrdinaryThreeRing)).commRingCatIsoToRingEquiv
  let a := baseChartFrame .state
  change e (freeChartLinearMapMatrixEquiv (Iso.refl _)
    ((originalOrdinaryUnitTest negative).frame () .state) a.hom (0 : Fin 1) (0 : Fin 1)) = _
  let b := (originalOrdinaryUnitTest negative).frame () .state
  let entry (F : Matrix (Fin 1) (Fin 1) Γ(Y, ⊤)) := e (F 0 0)
  calc
    _ = entry (freeSheafLinearMapMatrixEquiv Y 1 1 (a.hom ≫ b.inv)) :=
      congrArg entry (frame_entry (Y := Y) a b)
    _ = _ := by
      cases negative
      · change entry (freeSheafLinearMapMatrixEquiv Y 1 1 (a.hom ≫ a.inv)) = 1
        have normal := congrArg (fun g => entry (freeSheafLinearMapMatrixEquiv Y 1 1 g)) a.hom_inv_id
        refine normal.trans ?_
        change e (freeSheafLinearMapMatrixEquiv Y 1 1 (𝟙 _) 0 0) = 1
        rw [freeSheafLinearMapMatrix_id, Matrix.one_apply, if_pos rfl, map_one]
      · let g := signedFree Y
        change entry (freeSheafLinearMapMatrixEquiv Y 1 1 (a.hom ≫ a.inv ≫ g.hom)) = -1
        have normal := congrArg (fun f => entry (freeSheafLinearMapMatrixEquiv Y 1 1 f))
          (Iso.hom_inv_id_assoc a g.hom)
        refine normal.trans ?_
        change e (freeSheafLinearMapMatrixEquiv Y 1 1 (signedFree Y).hom 0 0) = -1
        rw [ordinary_signed_entry, map_neg, map_one]

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
