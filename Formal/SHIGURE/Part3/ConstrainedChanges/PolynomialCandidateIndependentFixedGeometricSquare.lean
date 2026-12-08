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
    A.affineCover.X a.index →+* Γ(Y, ⊤) :=
  a.hom.appTop.hom.comp (Scheme.ΓSpecIso (A.affineCover.X a.index)).commRingCatIsoToRingEquiv.symm.toRingHom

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
      Matrix.GeneralLinearGroup.map (A.chartLegCoefficients a) ((A.affineFixedIdentificationMatrices a.index f).matrices s) := by
  let e := (Scheme.ΓSpecIso (A.affineCover.X a.index)).commRingCatIsoToRingEquiv
  let G := A.affineFixedSectionGL a.index f s
  calc
    _ = Matrix.GeneralLinearGroup.map a.hom.appTop.hom G := A.chartFixedGLOn_pullback a f s
    _ = Matrix.GeneralLinearGroup.map (A.chartLegCoefficients a) (Matrix.GeneralLinearGroup.map e.toRingHom G) :=
      inverseScalarNormalization e a.hom.appTop.hom G
    _ = _ := congrArg (Matrix.GeneralLinearGroup.map (A.chartLegCoefficients a))
      (A.affineFixedIdentificationMatrices_sectionGL a.index f s).symm

private theorem transportSquare_eq {L : Type u} [Group L] {G H V G' H' V' : L}
    (hG : G = G') (hH : H = H') (hV : V = V')
    (forward : V * G = H) (backward : H⁻¹ * V = G⁻¹) :
    V' * G' = H' ∧ H'⁻¹ * V' = G'⁻¹ := by
  cases hG
  cases hH
  cases hV
  exact ⟨forward, backward⟩

/-- The actual full GL of each named fixed mark obeys both transport
equalities under the two projections of each original geometric overlap. -/
theorem affineFixedIdentification_geometric_overlap (r l : A.affineCover.I₀)
    (f : P.FixedBlock) (s : (P.fixedSignature f).SortType) :
    let a := A.chartOverlapLeft r l
    let b := A.chartOverlapRight r l
    let G := Matrix.GeneralLinearGroup.map (A.chartLegCoefficients a) ((A.affineFixedIdentificationMatrices r f).matrices s)
    let H := Matrix.GeneralLinearGroup.map (A.chartLegCoefficients b) ((A.affineFixedIdentificationMatrices l f).matrices s)
    let V := rankCastGL (P.fixedRanks f s)
      (A.chartOverlapTransitionGL r l (P.fixedVertex f) ((P.fixedNames f).val.onSort s))
    V * G = H ∧ H⁻¹ * V = G⁻¹ := by
  let a := A.chartOverlapLeft r l
  let b := A.chartOverlapRight r l
  exact transportSquare_eq (A.chartFixedGLOn_chartMatrix a f s) (A.chartFixedGLOn_chartMatrix b f s)
    (A.chartFixedTargetGLOn_ambient a b f s) (A.chartFixedGLOn_transport a b f s)
    (A.chartFixedGLOn_inverse_transport a b f s)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
