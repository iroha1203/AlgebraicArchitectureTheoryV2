import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafNaturalZeroAndIdentity

/-! # Actual positive and negative instances of the sheaf degree bound

Implementation notes: zero and identity are independent families on all
test schemes, before any coefficient classification. Free coordinates send
zero to zero and identity to the generic variables by the established point
equivalence. On the actual structure line over Spec ℤ, the latter polynomial
has degree one because the native section ring is nontrivial via ΓSpecIso.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations.SymmetricSheafDegreeExamples

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent

/-- The actual structure line has the usual singleton basis on each affine chart. -/
private def structureLineBasis (X : Scheme.{u}) (U : X.affineOpens) :
    Module.Basis (ULift.{u} Unit) Γ(X, U.1) ((unitModule X).val.obj (op U.1)) :=
  Module.Basis.singleton (ULift.{u} Unit) Γ(X, U.1)

/-- A concrete positive instance of the new predicate on the structure line over Spec ℤ. -/
theorem specInt_zero_hasDegreeLE_zero :
    let X := Spec (.of ℤ)
    HasSheafDegreeLE (unitModule X) (unitModule X) 0
      (zeroNaturalMap (unitModule X) (unitModule X)) :=
  zero_hasDegreeLE_zero _ _

/-- The actual identity on the structure line over Spec ℤ fails degree zero at the full generic algebra. -/
theorem specInt_identity_not_hasDegreeLE_zero :
    let X := Spec (.of ℤ)
    ¬ HasSheafDegreeLE (unitModule X) (unitModule X) 0
      (SheafNaturalMap.identity (unitModule X)) := by
  dsimp only
  let X := Spec (.of ℤ)
  let E := unitModule X
  let U : X.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let qc : IsQuasiCoherentModule E := RealizationFamilies.unitModule_isQuasiCoherent X
  let b := structureLineBasis X U
  letI : Nontrivial Γ(X, U.1) :=
    (Scheme.ΓSpecIso (.of ℤ)).commRingCatIsoToRingEquiv.surjective.nontrivial
  intro h
  have hd := h qc qc U (ULift Unit) (ULift Unit) b b (⟨()⟩ : ULift Unit)
  rw [identity_generic, MvPolynomial.totalDegree_X] at hd
  exact (by decide : ¬ (1 : ℕ) ≤ 0) hd

end SHIGURE.PolynomialRealizations.SymmetricSheafDegreeExamples
