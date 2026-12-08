import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentFixedOverlapReadout

/-! # The original chart's named fixed matrices satisfy the geometric overlap square -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointPairwise.RawPairwiseGL PolynomialCandidateComparisonFrames

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    {Y : Scheme.{u}} {q : Y ⟶ T.left}

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

/-- Transporting a free frame along its rank equality induces the same carrier transition matrix. -/
private theorem rankFrame_transition {X : Scheme.{u}} {m n : ℕ} {M : X.Modules} (w : n = m)
    (a b : Marked.freeModuleSheaf X n ≅ M) :
    framedCarrierIsoEquiv (rankFrame w a) (rankFrame w b) (Iso.refl _) =
      rankCastGL w (framedCarrierIsoEquiv a b (Iso.refl _)) := by
  cases w
  simp only [rankFrame, rankCastGL, eqToIso_refl, Iso.refl_trans]

/-- The fixed-target transition is the prescribed rank transport of the
same ambient overlap GL. -/
theorem chartFixedTargetGLOn_ambient (a b : A.AffineChartLeg q) (f : P.FixedBlock)
    (s : (P.fixedSignature f).SortType) :
    A.chartFixedTargetGLOn a b f s =
      rankCastGL (P.fixedRanks f s)
        (A.chartTransitionGL a b (P.fixedVertex f) ((P.fixedNames f).val.onSort s)) :=
  rankFrame_transition _ _ _

/-- The original coefficient ring maps to the sections of the test through
the actual chart projection and the inverse Gamma-Spec normalization. -/
noncomputable def chartLegCoefficients (a : A.AffineChartLeg q) :
    a.chart.ring →+* Γ(Y, ⊤) :=
  a.hom.appTop.hom.comp (Scheme.ΓSpecIso (a.chart.ring)).commRingCatIsoToRingEquiv.symm.toRingHom

/-- Entrywise scalar and coordinate ring comparisons preserve inversion of both original matrices. -/
private theorem inverseScalarNormalization {S R U : Type u} [CommRing S] [CommRing R] [CommRing U]
    {n : ℕ} (e : S ≃+* R) (g : S →+* U) (G : Matrix.GeneralLinearGroup (Fin n) S) :
    Matrix.GeneralLinearGroup.map g G =
      Matrix.GeneralLinearGroup.map (g.comp e.symm.toRingHom) (Matrix.GeneralLinearGroup.map e.toRingHom G) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change g (G i j) = g (e.symm (e (G i j)))
  rw [e.symm_apply_apply]

/-- Entrywise pullback of the original chart coefficients, with both the
forward and inverse matrices of the original named mark retained. -/
theorem chartFixedGLOn_chartMatrix (a : A.AffineChartLeg q) (f : P.FixedBlock)
    (s : (P.fixedSignature f).SortType) :
    A.chartFixedGLOn a f s =
      Matrix.GeneralLinearGroup.map (A.chartLegCoefficients a) ((A.affineFixedIdentificationMatrices a.chart f).matrices s) := by
  let e := (Scheme.ΓSpecIso (a.chart.ring)).commRingCatIsoToRingEquiv
  let G := A.affineFixedSectionGL a.chart f s
  calc
    _ = Matrix.GeneralLinearGroup.map a.hom.appTop.hom G := A.chartFixedGLOn_pullback a f s
    _ = Matrix.GeneralLinearGroup.map (A.chartLegCoefficients a) (Matrix.GeneralLinearGroup.map e.toRingHom G) :=
      inverseScalarNormalization e a.hom.appTop.hom G
    _ = _ := congrArg (Matrix.GeneralLinearGroup.map (A.chartLegCoefficients a))
      (A.affineFixedIdentificationMatrices_sectionGL a.chart f s).symm

/-- Transport the square and its inverse equation along the three actual matrix readouts. -/
private theorem transportSquare_eq {L : Type u} [Group L] {G H V G' H' V' : L}
    (hG : G = G') (hH : H = H') (hV : V = V')
    (forward : V * G = H) (backward : H⁻¹ * V = G⁻¹) :
    V' * G' = H' ∧ H'⁻¹ * V' = G'⁻¹ := by
  cases hG
  cases hH
  cases hV
  exact ⟨forward, backward⟩

/-- The named fixed matrices satisfy the geometric transport square on
a common test through the two specified original affine charts. -/
theorem fixedIdentification_geometric_test (a b : A.AffineChartLeg q)
    (f : P.FixedBlock) (s : (P.fixedSignature f).SortType) :
    let G := Matrix.GeneralLinearGroup.map (A.chartLegCoefficients a)
      ((A.affineFixedIdentificationMatrices a.chart f).matrices s)
    let H := Matrix.GeneralLinearGroup.map (A.chartLegCoefficients b)
      ((A.affineFixedIdentificationMatrices b.chart f).matrices s)
    let V := rankCastGL (P.fixedRanks f s)
      (A.chartTransitionGL a b (P.fixedVertex f) ((P.fixedNames f).val.onSort s))
    V * G = H ∧ H⁻¹ * V = G⁻¹ :=
  transportSquare_eq (A.chartFixedGLOn_chartMatrix a f s) (A.chartFixedGLOn_chartMatrix b f s)
    (A.chartFixedTargetGLOn_ambient a b f s) (A.chartFixedGLOn_transport a b f s)
    (A.chartFixedGLOn_inverse_transport a b f s)

/-- Both coefficient pulls in the named square are those of the two
projections from the literal geometric fiber product of affine charts. -/
theorem fixedIdentification_geometric_overlap (c d : A.FramedAffineChart)
    (f : P.FixedBlock) (s : (P.fixedSignature f).SortType) :
    let a := A.chartOverlapLeft c d
    let b := A.chartOverlapRight c d
    let G := Matrix.GeneralLinearGroup.map (A.chartLegCoefficients a)
      ((A.affineFixedIdentificationMatrices c f).matrices s)
    let H := Matrix.GeneralLinearGroup.map (A.chartLegCoefficients b)
      ((A.affineFixedIdentificationMatrices d f).matrices s)
    let V := rankCastGL (P.fixedRanks f s)
      (A.chartOverlapTransitionGL c d (P.fixedVertex f) ((P.fixedNames f).val.onSort s))
    V * G = H ∧ H⁻¹ * V = G⁻¹ :=
  A.fixedIdentification_geometric_test (A.chartOverlapLeft c d) (A.chartOverlapRight c d) f s

/-- The same square applies to every pair of the simultaneous affine cover. -/
theorem affineFixedIdentification_geometric_overlap (r l : A.affineCover.I₀)
    (f : P.FixedBlock) (s : (P.fixedSignature f).SortType) :
    let c := A.affineChart r
    let d := A.affineChart l
    let a := A.chartOverlapLeft c d
    let b := A.chartOverlapRight c d
    let G := Matrix.GeneralLinearGroup.map (A.chartLegCoefficients a)
      ((A.affineFixedIdentificationMatrices c f).matrices s)
    let H := Matrix.GeneralLinearGroup.map (A.chartLegCoefficients b)
      ((A.affineFixedIdentificationMatrices d f).matrices s)
    let V := rankCastGL (P.fixedRanks f s)
      (A.chartOverlapTransitionGL c d (P.fixedVertex f) ((P.fixedNames f).val.onSort s))
    V * G = H ∧ H⁻¹ * V = G⁻¹ :=
  A.fixedIdentification_geometric_overlap (A.affineChart r) (A.affineChart l) f s

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
