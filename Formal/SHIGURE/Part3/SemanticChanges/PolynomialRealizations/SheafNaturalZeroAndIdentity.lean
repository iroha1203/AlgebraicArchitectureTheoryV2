import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialCoordinates

/-! # Generic affine coordinates of the zero and identity sheaf maps -/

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
theorem affinePointEquiv_zero (E : X.Modules) (qc : IsQuasiCoherentModule E)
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

end SHIGURE.PolynomialRealizations.SymmetricSheafDegreeExamples
