import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialCoordinates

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

variable {X : Scheme.{u}}

/-- The constant zero map is independently defined on every actual scheme-valued point. -/
def zeroNaturalMap (E F : X.Modules) : SheafNaturalMap E F where
  app _ _ _ := 0
  naturality _ f _ := by
    simp only [modulePointPullback, (Scheme.Modules.pullback f).map_zero,
      Limits.comp_zero, Limits.zero_comp]

/-- The actual affine point-coordinate equivalence sends the zero point to the zero tuple. -/
private theorem affinePointEquiv_zero (E : X.Modules) (qc : IsQuasiCoherentModule E)
    (U : X.affineOpens) {ι : Type u} [Finite ι]
    (b : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (S : Type u) [CommRing S] [Algebra Γ(X, U.1) S] :
    sheafAffineAlgebraPointEquiv E qc U b S 0 = 0 := by
  let g := sheafAffineAlgebraTest U S
  let V : (Spec (.of S)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have inside : V.1 ≤ g ⁻¹ᵁ U.1 := by
    simp only [g, V, sheafAffineAlgebraTest, Scheme.Hom.comp_preimage,
      U.property.fromSpec_preimage_self, Scheme.Hom.preimage_top, le_refl]
  let A := Γ(Spec (.of S), ⊤)
  letI : Algebra Γ(X, U.1) A := (g.appLE U.1 V.1 inside).hom.toAlgebra
  let e := affinePullbackSectionsEquiv g E qc U V inside
  change (fun i => (Scheme.ΓSpecIso (.of S)).hom
    ((b.baseChange A).equivFun (e.symm (modulePointTopEquiv E g 0)) i)) = 0
  have hz : modulePointTopEquiv E g 0 = 0 := by
    rw [modulePointTopEquiv_apply]
    rfl
  rw [hz]
  simp only [map_zero, Pi.zero_apply]
  rfl

/-- At the full generic algebra, the independent zero family extracts the zero polynomial. -/
theorem zero_generic (E F : X.Modules)
    (qcE : IsQuasiCoherentModule E) (qcF : IsQuasiCoherentModule F)
    (U : X.affineOpens) {ι κ : Type u} [Finite ι] [Finite κ]
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1))) (j : κ) :
    sheafAffineGenericPolynomial (zeroNaturalMap E F) qcE qcF U bE bF j = 0 := by
  change sheafAffineAlgebraPointEquiv F qcF U bF (MvPolynomial ι Γ(X, U.1)) 0 j = 0
  exact congrFun (affinePointEquiv_zero F qcF U bF (MvPolynomial ι Γ(X, U.1))) j

/-- The zero family satisfies the new predicate at degree zero on all actual affine charts. -/
theorem zero_hasDegreeLE_zero (E F : X.Modules) :
    HasSheafDegreeLE E F 0 (zeroNaturalMap E F) := by
  intro qcE qcF U ι κ _ _ bE bF j
  simpa only [zero_generic, MvPolynomial.totalDegree_zero] using (le_rfl : (0 : ℕ) ≤ 0)

/-- Generic extraction of the independent identity family is the original variable, not a chosen coefficient. -/
theorem identity_generic (E : X.Modules) (qc : IsQuasiCoherentModule E)
    (U : X.affineOpens) {ι : Type u} [Finite ι]
    (b : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1))) (j : ι) :
    sheafAffineGenericPolynomial (SheafNaturalMap.identity E) qc qc U b b j =
      MvPolynomial.X j := by
  change sheafAffineAlgebraPointEquiv E qc U b (MvPolynomial ι Γ(X, U.1))
    ((sheafAffineAlgebraPointEquiv E qc U b (MvPolynomial ι Γ(X, U.1))).symm
      MvPolynomial.X) j = MvPolynomial.X j
  exact congrFun ((sheafAffineAlgebraPointEquiv E qc U b
    (MvPolynomial ι Γ(X, U.1))).apply_symm_apply MvPolynomial.X) j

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
