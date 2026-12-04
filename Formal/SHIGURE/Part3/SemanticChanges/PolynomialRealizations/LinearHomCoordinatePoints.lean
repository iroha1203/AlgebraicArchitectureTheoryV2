import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LinearHomQuotientPoints
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.UniversalLinearMatrixTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.UniversalLinearResidualSpecialization
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FixedLinearPrimitiveChanges

/-! # Coordinate points of the fixed natural linear Hom

Theorem 7.8 identifies the quotient of the actual universal residual ideal with
all independent fixed natural linear changes, on every algebra over the test
ring. The original interpretation, endpoint models and rank identifications
are retained throughout.

## Implementation notes

The semantic type is the existing all-algebra primitive-change type. The
correspondence restricts the free polynomial algebra's point equivalence using
the actual preservation equations. Scalar transport is defined independently
by restriction of the original semantic family; its preservation proof uses
the existing base-change construction and discharges the two-stage endpoint
comparison. Thus naturality compares the algebraic construction with semantic
restriction rather than defining restriction through the correspondence.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial

variable {R : Type u} [CommRing R] {T₀ T₁ : Theory.{u}}
  [IsEmpty T₀.signature.Rel] [IsEmpty T₀.signature.Partial]
  [IsEmpty T₁.signature.Rel] [IsEmpty T₁.signature.Partial]
  {m : T₀.signature.SortType → ℕ} {n : T₁.signature.SortType → ℕ}
  (i : Interpretation T₀ T₁) (A : NaturalModel R T₀ m) (B : NaturalModel R T₁ n)
  (fixed : Set T₀.signature.SortType)
  (ranks : ∀ s ∈ fixed, n (i.onSort s) = m s)
  (S : Type u) [CommRing S] [Algebra R S]

/-- Theorem 7.8's semantic points are independent fixed changes on all S-algebras. -/
abbrev LinearHomSemanticPoint :=
  FixedNaturalLinearChange i (A.baseChange (algebraMap R S))
    (B.baseChange (algebraMap R S)) fixed ranks

/-- Restrict the universal fixed-family correspondence to the actual preservation ideal. -/
def linearHomAmbientPointEquiv :
    LinearHomAmbientPoint i A B fixed ranks S ≃
      LinearHomSemanticPoint i A B fixed ranks S where
  toFun φ :=
    ⟨⟨(universalFixedFamilyPointEquiv (R := R) fixed ranks S φ.val).val, by
      rw [universalFixedFamilyPointEquiv_val]
      exact (linearHomResidualIdeal_le_ker_iff_preserves i A B fixed ranks φ.val).1
        φ.property⟩,
      (universalFixedFamilyPointEquiv (R := R) fixed ranks S φ.val).property⟩
  invFun H := by
    let K := (⟨H.val.val, H.property⟩ :
      {K : NaturalLinearStateFamily S i.onSort m n // fixesSharedSorts fixed ranks K})
    let φ := (universalFixedFamilyPointEquiv (R := R) fixed ranks S).symm K
    refine ⟨φ, (linearHomResidualIdeal_le_ker_iff_preserves i A B fixed ranks φ).2 ?_⟩
    rw [← universalFixedFamilyPointEquiv_val (R := R) fixed ranks S φ]
    have same := congrArg Subtype.val
      ((universalFixedFamilyPointEquiv (R := R) fixed ranks S).apply_symm_apply K)
    rw [same]
    exact H.val.property
  left_inv φ := by
    apply Subtype.ext
    exact (universalFixedFamilyPointEquiv (R := R) fixed ranks S).symm_apply_apply φ.val
  right_inv H := by
    apply Subtype.ext
    apply Subtype.ext
    change (universalFixedFamilyPointEquiv (R := R) fixed ranks S
      ((universalFixedFamilyPointEquiv (R := R) fixed ranks S).symm
        ⟨H.val.val, H.property⟩)).val = H.val.val
    exact congrArg Subtype.val
      ((universalFixedFamilyPointEquiv (R := R) fixed ranks S).apply_symm_apply
        ⟨H.val.val, H.property⟩)

/-- The ambient semantic point has exactly the independently evaluated universal family. -/
theorem linearHomAmbientPointEquiv_val
    (φ : LinearHomAmbientPoint i A B fixed ranks S) :
    (linearHomAmbientPointEquiv i A B fixed ranks S φ).val.val =
      ((universalStateMatrix (R := R) fixed ranks).map φ.val.toRingHom).toNatural :=
  universalFixedFamilyPointEquiv_val (R := R) fixed ranks S φ.val

/-- Theorem 7.8: quotient-ring points and all fixed natural linear changes recover each other. -/
def linearHomPointEquiv :
    (LinearHomCoordinateRing i A B fixed ranks →ₐ[R] S) ≃
      LinearHomSemanticPoint i A B fixed ranks S :=
  (linearHomQuotientPointEquiv i A B fixed ranks S).trans
    (linearHomAmbientPointEquiv i A B fixed ranks S)

/-- The representing point retains the exact specialized universal family on all S-algebras. -/
theorem linearHomPointEquiv_val
    (f : LinearHomCoordinateRing i A B fixed ranks →ₐ[R] S) :
    (linearHomPointEquiv i A B fixed ranks S f).val.val =
      ((universalStateMatrix (R := R) fixed ranks).map
        (f.comp (Ideal.Quotient.mkₐ R (linearHomResidualIdeal i A B fixed ranks))).toRingHom
      ).toNatural :=
  linearHomAmbientPointEquiv_val i A B fixed ranks S _

/-- Every recovered actual model arrow evaluates the original specialized matrix on its carrier. -/
theorem linearHomPointEquiv_toModelHom_apply
    (f : LinearHomCoordinateRing i A B fixed ranks →ₐ[R] S)
    (T : Type u) [CommRing T] [Algebra S T] (s : T₀.signature.SortType)
    (x : Fin (m s) → T) :
    (((linearHomPointEquiv i A B fixed ranks S f).val).toModelHom T).hom.onSort s x =
      (((universalStateMatrix (R := R) fixed ranks).map
        (f.comp (Ideal.Quotient.mkₐ R (linearHomResidualIdeal i A B fixed ranks))).toRingHom
      ).toNatural).app T s x := by
  rw [NaturalLinearPrimitiveChange.toModelHom_apply, linearHomPointEquiv_val]

/-- Reading a quotient variable at the inverse point recovers the original semantic matrix entry. -/
theorem linearHomPointEquiv_symm_X
    (H : LinearHomSemanticPoint i A B fixed ranks S)
    (v : UniversalMatrixVariable i.onSort m n fixed) :
    (linearHomPointEquiv i A B fixed ranks S).symm H
        (Ideal.Quotient.mkₐ R (linearHomResidualIdeal i A B fixed ranks) (X v)) =
      H.val.val.matrices v.1.val v.2.1 v.2.2 := by
  change (universalFixedFamilyPointEquiv (R := R) fixed ranks S).symm
    ⟨H.val.val, H.property⟩ (X v) = _
  exact universalFixedFamilyPointEquiv_symm_X (R := R) fixed ranks S _ v

variable {S} {S' : Type u} [CommRing S'] [Algebra R S']

/-- Independently restrict semantic changes along a test-algebra map, using actual base change. -/
def LinearHomSemanticPoint.mapTestAlgebra
    (H : LinearHomSemanticPoint i A B fixed ranks S) (g : S →ₐ[R] S') :
    LinearHomSemanticPoint i A B fixed ranks S' := by
  refine ⟨⟨H.val.val.semanticBaseChange g.toRingHom, ?_⟩,
    (H.baseChange g.toRingHom).property⟩
  have preserved := (H.baseChange g.toRingHom).val.property
  change LinearPreservesAll i ((A.baseChange (algebraMap R S)).baseChange g.toRingHom)
    ((B.baseChange (algebraMap R S)).baseChange g.toRingHom)
    (H.val.val.semanticBaseChange g.toRingHom) at preserved
  rw [NaturalModel.baseChange_algebraMap A g, NaturalModel.baseChange_algebraMap B g]
    at preserved
  exact preserved

/-- The transported semantic family's data is scalar restriction of the original family. -/
theorem LinearHomSemanticPoint.mapTestAlgebra_val
    (H : LinearHomSemanticPoint i A B fixed ranks S) (g : S →ₐ[R] S') :
    (H.mapTestAlgebra i A B fixed ranks g).val.val =
      H.val.val.semanticBaseChange g.toRingHom := rfl

/-- Semantic transport evaluates the original carrier family on the restricted coefficient algebra. -/
theorem LinearHomSemanticPoint.mapTestAlgebra_toModelHom_apply
    (H : LinearHomSemanticPoint i A B fixed ranks S) (g : S →ₐ[R] S')
    (T : Type u) [CommRing T] [Algebra S' T] (s : T₀.signature.SortType)
    (x : Fin (m s) → T) :
    letI : Algebra S T := Algebra.compHom T g.toRingHom
    (((H.mapTestAlgebra i A B fixed ranks g).val).toModelHom T).hom.onSort s x =
      H.val.val.app T s x := rfl

/-- Theorem 7.8's point equivalence is natural for every test-algebra homomorphism. -/
theorem linearHomPointEquiv_natural
    (f : LinearHomCoordinateRing i A B fixed ranks →ₐ[R] S) (g : S →ₐ[R] S') :
    linearHomPointEquiv i A B fixed ranks S' (g.comp f) =
      (linearHomPointEquiv i A B fixed ranks S f).mapTestAlgebra i A B fixed ranks g := by
  apply Subtype.ext
  apply Subtype.ext
  change (universalFixedFamilyPointEquiv (R := R) fixed ranks S'
      (g.comp (f.comp (Ideal.Quotient.mkₐ R (linearHomResidualIdeal i A B fixed ranks))))
    ).val =
    (universalFixedFamilyPointEquiv (R := R) fixed ranks S
      (f.comp (Ideal.Quotient.mkₐ R (linearHomResidualIdeal i A B fixed ranks)))
    ).val.semanticBaseChange g.toRingHom
  exact universalFixedFamilyPointEquiv_naturality (R := R) fixed ranks g _

/-- Identity transport fixes the independently supplied semantic point. -/
theorem LinearHomSemanticPoint.mapTestAlgebra_id
    (H : LinearHomSemanticPoint i A B fixed ranks S) :
    H.mapTestAlgebra i A B fixed ranks (AlgHom.id R S) = H := by
  apply Subtype.ext
  apply Subtype.ext
  exact H.val.val.semanticBaseChange_id

/-- Composition of test-algebra maps agrees with successive independent semantic transport. -/
theorem LinearHomSemanticPoint.mapTestAlgebra_comp
    {S'' : Type u} [CommRing S''] [Algebra R S'']
    (H : LinearHomSemanticPoint i A B fixed ranks S)
    (g : S →ₐ[R] S') (h : S' →ₐ[R] S'') :
    (H.mapTestAlgebra i A B fixed ranks g).mapTestAlgebra i A B fixed ranks h =
      H.mapTestAlgebra i A B fixed ranks (h.comp g) := by
  apply Subtype.ext
  apply Subtype.ext
  exact H.val.val.semanticBaseChange_comp g.toRingHom h.toRingHom

end SHIGURE.PolynomialRealizations
