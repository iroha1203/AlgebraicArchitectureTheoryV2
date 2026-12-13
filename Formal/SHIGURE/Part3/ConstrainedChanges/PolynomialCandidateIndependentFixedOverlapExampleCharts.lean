import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentFixedOverlapExampleDiagram
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentFixedGeometricSquare

/-! # The two original localization charts and their signed coefficient readouts -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open RealizationFamilies.Quotient PolynomialCandidatePointPairwise.RawPairwiseGL
open PolynomialCandidateComparisonFrames
open ActualModelExamples SheafPolynomialQuadraticExamples SheafPolynomialTwoThreeDescentExamples

/-- First chart ring for Theorem 8.6. Inverting two gives the chart where the fixed reduct can be
read in the pulled ambient frames. -/
private abbrev TwoRing := Localization.Away (2 : ℤ)
/-- Second chart ring for Theorem 8.6. Inverting three gives the chart where the parameter frame is
negated before passage to the overlap. -/
private abbrev ThreeRing := Localization.Away (3 : ℤ)

/-- The original single parameter carrier has a rank-one general linear group. -/
abbrev RankOneGL (R : Type) [CommRing R] := Matrix.GeneralLinearGroup (Fin 1) R

/-- The original D(2) chart with the canonical pulled ambient frames. -/
def two : diagram.FramedAffineChart where
  ring := .of TwoRing
  map := localMap 0
  frame _ s := pullFreeFrame (localMap 0) (baseFrame s)
  frame_shared v s h := (noShared v s h).elim

/-- The original D(3) chart uses the negative parameter frame, chosen on
D(3) itself before restriction to any common test. -/
def three : diagram.FramedAffineChart where
  ring := .of ThreeRing
  map := localMap 1
  frame _ s := match s with
    | .parameter =>
      (freeSheafAutomorphismMulEquiv (localScheme 1) 1).symm (-1) ≪≫
        pullFreeFrame (localMap 1) (baseFrame .parameter)
    | .state => pullFreeFrame (localMap 1) (baseFrame .state)
    | .value => pullFreeFrame (localMap 1) (baseFrame .value)
  frame_shared v s h := (noShared v s h).elim

/-- Actual extension of a rank-one matrix preserves its negative identity. -/
private theorem mapNegOne {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) :
    Matrix.GeneralLinearGroup.map g (-1 : RankOneGL R) = -1 := by
  apply Units.ext
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply, Units.val_neg, Units.val_one, Matrix.neg_apply, map_neg,
    Units.val_neg, Units.val_one, Matrix.neg_apply]
  fin_cases i
  fin_cases j
  simp

/-- The matrix of each original named sign survives the actual coefficient map. -/
private theorem mapMarkSign {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (f : FixedName) :
    Matrix.GeneralLinearGroup.map g (markSign R f) = markSign S f := by
  cases f
  · exact map_one _
  · exact mapNegOne g

attribute [local instance] diagramFixedRelEmpty diagramFixedPartialEmpty

/-- Read each original fixed mark after pullback in the unmodified pulled frames. -/
private theorem markInPulledFrames {X : Scheme} (g : X ⟶ base) (f : spec.FixedBlock) :
    framedCarrierIsoEquiv (IndependentMarkedDiagram.fixedSourceFrameOn (P := spec) (T := integral) g f ())
      (pullFreeFrame g (baseFrame .parameter)) (((diagram.fixedMark f).pullback g).onSort ()) =
        markSign Γ(X, ⊤) f := by
  let a := originalFixedFrame (P := spec) (T := integral) f ()
  let b := baseFrame .parameter
  let c := (diagram.fixedMark f).onSort ()
  have baseRead : framedCarrierIsoEquiv a b c = markSign Γ(base, ⊤) f :=
    (framedCarrierIsoEquiv a b).apply_symm_apply _
  change framedCarrierIsoEquiv (pullFreeFrame g a) (pullFreeFrame g b)
    ((Scheme.Modules.pullback g).mapIso c) = _
  rw [framedCarrierIsoEquiv_pullback]
  let F : RankOneGL Γ(base, ⊤) → RankOneGL Γ(X, ⊤) := Matrix.GeneralLinearGroup.map g.appTop.hom
  exact (congrArg F baseRead).trans (mapMarkSign g.appTop.hom f)

/-- Negating the actual ambient frame negates the coordinate matrix of the same mark. -/
private theorem frameSign {X : Scheme} {M N : X.Modules}
    (a : Marked.freeModuleSheaf X 1 ≅ M) (b : Marked.freeModuleSheaf X 1 ≅ N) (c : M ≅ N) :
    framedCarrierIsoEquiv a ((freeSheafAutomorphismMulEquiv X 1).symm (-1) ≪≫ b) c =
      (-1 : RankOneGL Γ(X, ⊤)) * framedCarrierIsoEquiv a b c := by
  let E := freeSheafAutomorphismMulEquiv X 1
  let t := E.symm (-1) ≪≫ b
  have h : framedCarrierIsoEquiv t b (Iso.refl _) = (-1 : RankOneGL Γ(X, ⊤)) := by
    change E ((E.symm (-1) ≪≫ b) ≪≫ Iso.refl _ ≪≫ b.symm) = -1
    rw [Iso.refl_trans, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl, E.apply_symm_apply]
  have read := framedCarrierIsoEquiv_comp a t b c (Iso.refl _)
  rw [Iso.trans_refl, h] at read
  change framedCarrierIsoEquiv a t c = _
  calc
    framedCarrierIsoEquiv a t c = (-1 : RankOneGL Γ(X, ⊤)) *
        ((-1 : RankOneGL Γ(X, ⊤)) * framedCarrierIsoEquiv a t c) := by
      simp only [← mul_assoc, neg_mul_neg, one_mul]
    _ = _ := congrArg (fun G : RankOneGL Γ(X, ⊤) => (-1 : RankOneGL Γ(X, ⊤)) * G) read

/-- The original D(2) chart reads the original named sign in its given frame. -/
private theorem twoSection (f : spec.FixedBlock) :
    diagram.affineFixedSectionGL two f () = markSign Γ(Spec two.ring, ⊤) f := by
  unfold IndependentMarkedDiagram.affineFixedSectionGL
  simp only [rankFrame, eqToIso_refl, Iso.refl_trans]
  exact markInPulledFrames (localMap 0) f

/-- The signed D(3) ambient frame reverses the coordinate sign of each original mark. -/
private theorem threeSection (f : spec.FixedBlock) :
    diagram.affineFixedSectionGL three f () = (-1 : RankOneGL Γ(Spec three.ring, ⊤)) *
      markSign Γ(Spec three.ring, ⊤) f := by
  unfold IndependentMarkedDiagram.affineFixedSectionGL
  simp only [rankFrame, eqToIso_refl, Iso.refl_trans]
  let b := pullFreeFrame (localMap 1) (baseFrame .parameter)
  let a := IndependentMarkedDiagram.fixedSourceFrameOn (P := spec) (T := integral) (localMap 1) f ()
  let c := ((diagram.fixedMark f).pullback (localMap 1)).onSort ()
  change framedCarrierIsoEquiv a ((freeSheafAutomorphismMulEquiv (localScheme 1) 1).symm (-1) ≪≫ b) c =
    (-1 : RankOneGL Γ(localScheme 1, ⊤)) * markSign Γ(localScheme 1, ⊤) f
  exact (frameSign a b c).trans
    (congrArg (fun G : RankOneGL Γ(localScheme 1, ⊤) => (-1 : RankOneGL Γ(localScheme 1, ⊤)) * G)
      (markInPulledFrames (localMap 1) f))

/-- Pull the original chart matrix from D(2) along its actual coefficient map. -/
theorem twoMatrix {Y : Scheme} {q : Y ⟶ base} (p : Y ⟶ Spec two.ring)
    (hp : p ≫ two.map = q) (f : spec.FixedBlock) :
    let a : diagram.AffineChartLeg q := ⟨two, p, hp⟩
    Matrix.GeneralLinearGroup.map (diagram.chartLegCoefficients a)
      ((diagram.affineFixedIdentificationMatrices two f).matrices ()) = markSign Γ(Y, ⊤) f := by
  let a : diagram.AffineChartLeg q := ⟨two, p, hp⟩
  calc
    _ = Matrix.GeneralLinearGroup.map p.appTop.hom (diagram.affineFixedSectionGL two f ()) :=
      (diagram.chartFixedGLOn_chartMatrix a f ()).symm.trans (diagram.chartFixedGLOn_pullback a f ())
    _ = _ := by rw [twoSection, mapMarkSign]

/-- Pull the original chart matrix from D(3) along its actual coefficient map. -/
theorem threeMatrix {Y : Scheme} {q : Y ⟶ base} (p : Y ⟶ Spec three.ring)
    (hp : p ≫ three.map = q) (f : spec.FixedBlock) :
    let a : diagram.AffineChartLeg q := ⟨three, p, hp⟩
    Matrix.GeneralLinearGroup.map (diagram.chartLegCoefficients a)
      ((diagram.affineFixedIdentificationMatrices three f).matrices ()) =
      (-1 : RankOneGL Γ(Y, ⊤)) * markSign Γ(Y, ⊤) f := by
  let a : diagram.AffineChartLeg q := ⟨three, p, hp⟩
  calc
    _ = Matrix.GeneralLinearGroup.map p.appTop.hom (diagram.affineFixedSectionGL three f ()) :=
      (diagram.chartFixedGLOn_chartMatrix a f ()).symm.trans (diagram.chartFixedGLOn_pullback a f ())
    _ = _ := by rw [threeSection, map_mul, mapNegOne, mapMarkSign]

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample
