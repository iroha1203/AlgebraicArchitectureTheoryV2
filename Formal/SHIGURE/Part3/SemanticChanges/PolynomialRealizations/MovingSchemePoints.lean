import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingAffineScheme
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingPointReadout

/-! # Moving changes over arbitrary relative test schemes

Proposition 7.9 together with Appendix B.2 identifies every relative scheme
point with independent bounded endpoint models and their prescribed fixed
natural linear change over the actual global sections of the test scheme.

## Implementation notes

The equivalence composes the existing relative affine correspondence with the
full semantic classification. The coefficient algebra on global sections is
the one induced by the test scheme's structural morphism. For affine tests,
comparison uses the canonical algebra map into actual global sections rather
than identifying those sections definitionally with the original algebra.
The assumptions are the signatures, polynomial equations, degree bounds and
fixed data of Proposition 7.9; arbitrary test schemes need no affine hypothesis.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open CategoryTheory AlgebraicGeometry MvPolynomial

variable {R : Type u} [CommRing R] {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀)
  (E₁ : I₁ → ActualPolynomialEquation sig₁)
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁)
  (D : MovingFixedData R i m n K ρ)

/-- Proposition 7.9 and Appendix B.2 classify all relative test-scheme points
by the whole independent semantic point over structural global sections. -/
def movingSchemePointEquiv (T : Over (Spec (CommRingCat.of R))) :
    letI := globalSectionsAlgebra T
    (T ⟶ movingScheme E₀ E₁ d₀ d₁ D) ≃
      MovingTestSemanticPoint (S := Γ(T.left, ⊤)) E₀ E₁ d₀ d₁ D := by
  letI := globalSectionsAlgebra T
  exact (specOverPointEquiv T (MovingCoordinateRing E₀ E₁ d₀ d₁ D)).trans
    (movingPointEquiv E₀ E₁ d₀ d₁ D)

/-- The forward API reads the B.2 algebra map before recovering the original
source, target, bounds and full fixed change through `movingPointEquiv`. -/
theorem movingSchemePointEquiv_apply
    (T : Over (Spec (CommRingCat.of R))) (p : T ⟶ movingScheme E₀ E₁ d₀ d₁ D) :
    letI := globalSectionsAlgebra T
    movingSchemePointEquiv E₀ E₁ d₀ d₁ D T p =
      movingPointEquiv E₀ E₁ d₀ d₁ D
        (specOverPointEquiv T (MovingCoordinateRing E₀ E₁ d₀ d₁ D) p) := rfl

/-- The inverse API first descends independent semantic data to the full
coordinate quotient and then applies the inverse of Appendix B.2. -/
theorem movingSchemePointEquiv_symm
    (T : Over (Spec (CommRingCat.of R))) :
    letI := globalSectionsAlgebra T
    ∀ p : MovingTestSemanticPoint (S := Γ(T.left, ⊤)) E₀ E₁ d₀ d₁ D,
      (movingSchemePointEquiv E₀ E₁ d₀ d₁ D T).symm p =
        (specOverPointEquiv T (MovingCoordinateRing E₀ E₁ d₀ d₁ D)).symm
          ((movingPointEquiv E₀ E₁ d₀ d₁ D).symm p) := by
  letI := globalSectionsAlgebra T
  intro p
  rfl

/-- The algebra map read from the inverse scheme point is the original
semantic descent map, retaining every source, target and matrix coefficient. -/
theorem movingSchemePointEquiv_symm_globalSections
    (T : Over (Spec (CommRingCat.of R))) :
    letI := globalSectionsAlgebra T
    ∀ p : MovingTestSemanticPoint (S := Γ(T.left, ⊤)) E₀ E₁ d₀ d₁ D,
      specOverPointEquiv T (MovingCoordinateRing E₀ E₁ d₀ d₁ D)
        ((movingSchemePointEquiv E₀ E₁ d₀ d₁ D T).symm p) =
        (movingPointEquiv E₀ E₁ d₀ d₁ D).symm p := by
  letI := globalSectionsAlgebra T
  intro p
  rw [movingSchemePointEquiv_symm, Equiv.apply_symm_apply]

/-- Restricting arbitrary relative scheme points transports both original
endpoints and the entire fixed change along actual global-section pullback. -/
theorem movingSchemePointEquiv_natural
    {T T' : Over (Spec (CommRingCat.of R))}
    (f : T' ⟶ T) (p : T ⟶ movingScheme E₀ E₁ d₀ d₁ D) :
    letI := globalSectionsAlgebra T
    letI := globalSectionsAlgebra T'
    movingSchemePointEquiv E₀ E₁ d₀ d₁ D T' (f ≫ p) =
      (movingSchemePointEquiv E₀ E₁ d₀ d₁ D T p).mapTestAlgebra
        E₀ E₁ d₀ d₁ D (globalSectionsMap f) := by
  letI := globalSectionsAlgebra T
  letI := globalSectionsAlgebra T'
  rw [movingSchemePointEquiv_apply, specOverPointEquiv_precomp, movingPointEquiv_natural]
  rfl

/-- Independent semantic restriction also commutes with inverse scheme-point
classification; the resulting point is the actual composite of scheme maps. -/
theorem movingSchemePointEquiv_symm_natural
    {T T' : Over (Spec (CommRingCat.of R))} (f : T' ⟶ T) :
    letI := globalSectionsAlgebra T
    letI := globalSectionsAlgebra T'
    ∀ p : MovingTestSemanticPoint (S := Γ(T.left, ⊤)) E₀ E₁ d₀ d₁ D,
      (movingSchemePointEquiv E₀ E₁ d₀ d₁ D T').symm
          (p.mapTestAlgebra E₀ E₁ d₀ d₁ D (globalSectionsMap f)) =
        f ≫ (movingSchemePointEquiv E₀ E₁ d₀ d₁ D T).symm p := by
  letI := globalSectionsAlgebra T
  letI := globalSectionsAlgebra T'
  intro p
  apply (movingSchemePointEquiv E₀ E₁ d₀ d₁ D T').injective
  rw [Equiv.apply_symm_apply, movingSchemePointEquiv_natural, Equiv.apply_symm_apply]

/-- For every affine scheme point, the general correspondence agrees with
affine classification after the canonical algebra map into actual sections. -/
theorem movingSchemePointEquiv_affine
    (S : Type u) [CommRing S] [Algebra R S]
    (p : specOver S ⟶ movingScheme E₀ E₁ d₀ d₁ D) :
    letI := globalSectionsAlgebra (specOver (k := R) S)
    movingSchemePointEquiv E₀ E₁ d₀ d₁ D (specOver S) p =
      (affineMovingPointEquiv E₀ E₁ d₀ d₁ D S p).mapTestAlgebra E₀ E₁ d₀ d₁ D
        (specOverPointEquiv (specOver (k := R) S) S (𝟙 _)) := by
  letI := globalSectionsAlgebra (specOver (k := R) S)
  rw [movingSchemePointEquiv_apply, affineAlgebraPointEquiv_globalSections,
    movingPointEquiv_natural]
  rfl

/-- Inverse scheme classification reads each original bounded source
coefficient at its quotient variable, using the actual global-section map. -/
theorem movingSchemePointEquiv_symm_X_source
    (T : Over (Spec (CommRingCat.of R))) :
    letI := globalSectionsAlgebra T
    ∀ (p : MovingTestSemanticPoint (S := Γ(T.left, ⊤)) E₀ E₁ d₀ d₁ D)
      (c : BoundedPrimitiveCoefficientIndex m d₀),
      specOverPointEquiv T (MovingCoordinateRing E₀ E₁ d₀ d₁ D)
          ((movingSchemePointEquiv E₀ E₁ d₀ d₁ D T).symm p)
          (Ideal.Quotient.mkₐ R (movingChangeIdeal E₀ E₁ d₀ d₁ D) (X (.inl c))) =
        (boundedPrimitivePolynomialEquiv d₀).symm ⟨p.source.val, p.sourceBound⟩ c := by
  letI := globalSectionsAlgebra T
  intro p c
  rw [movingSchemePointEquiv_symm_globalSections]
  exact movingPointEquiv_symm_X_source E₀ E₁ d₀ d₁ D p c

/-- The independent target coefficients are read through the same actual
global-section map, without identifying a scheme with its coordinate algebra. -/
theorem movingSchemePointEquiv_symm_X_target
    (T : Over (Spec (CommRingCat.of R))) :
    letI := globalSectionsAlgebra T
    ∀ (p : MovingTestSemanticPoint (S := Γ(T.left, ⊤)) E₀ E₁ d₀ d₁ D)
      (c : BoundedPrimitiveCoefficientIndex n d₁),
      specOverPointEquiv T (MovingCoordinateRing E₀ E₁ d₀ d₁ D)
          ((movingSchemePointEquiv E₀ E₁ d₀ d₁ D T).symm p)
          (Ideal.Quotient.mkₐ R (movingChangeIdeal E₀ E₁ d₀ d₁ D) (X (.inr (.inl c)))) =
        (boundedPrimitivePolynomialEquiv d₁).symm ⟨p.target.val, p.targetBound⟩ c := by
  letI := globalSectionsAlgebra T
  intro p c
  rw [movingSchemePointEquiv_symm_globalSections]
  exact movingPointEquiv_symm_X_target E₀ E₁ d₀ d₁ D p c

/-- Every free entry of the original change matrix is recovered from the
scheme point produced by inverse classification. -/
theorem movingSchemePointEquiv_symm_X_matrix
    (T : Over (Spec (CommRingCat.of R))) :
    letI := globalSectionsAlgebra T
    ∀ (p : MovingTestSemanticPoint (S := Γ(T.left, ⊤)) E₀ E₁ d₀ d₁ D)
      (v : UniversalMatrixVariable i.onSort m n D.fixedSorts),
      specOverPointEquiv T (MovingCoordinateRing E₀ E₁ d₀ d₁ D)
          ((movingSchemePointEquiv E₀ E₁ d₀ d₁ D T).symm p)
          (Ideal.Quotient.mkₐ R (movingChangeIdeal E₀ E₁ d₀ d₁ D) (X (.inr (.inr v)))) =
        p.change.val.val.matrices v.1.val v.2.1 v.2.2 := by
  letI := globalSectionsAlgebra T
  intro p v
  rw [movingSchemePointEquiv_symm_globalSections]
  exact movingPointEquiv_symm_X_matrix E₀ E₁ d₀ d₁ D p v

end SHIGURE.PolynomialRealizations
