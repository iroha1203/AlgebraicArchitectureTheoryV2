import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingEndpointSpecialization
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingPointNaturality

/-! # Naturality of the strict endpoint specialization

The independently defined moving transport preserves the slice at the scalar
extensions of the original models. Its comparison with fixed-Hom transport
is proved on the complete matrix of the original natural family.
-/
universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

variable {R S S' : Type u} [CommRing R] [CommRing S] [CommRing S']
  [Algebra R S] [Algebra R S'] {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀)
  (E₁ : I₁ → ActualPolynomialEquation sig₁)
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁)
  (D : MovingFixedData R i m n K ρ)
  (A : NaturalModel R (equationTheory E₀) m)
  (B : NaturalModel R (equationTheory E₁) n)

/-- Restrict the original moving point and retain its two strict endpoint identities. -/
def MovingEndpointSlice.mapTestAlgebra
    (p : MovingEndpointSlice (S := S) E₀ E₁ d₀ d₁ D A B) (g : S →ₐ[R] S') :
    MovingEndpointSlice (S := S') E₀ E₁ d₀ d₁ D A B := by
  refine ⟨p.val.mapTestAlgebra E₀ E₁ d₀ d₁ D g, ?_, ?_⟩
  · apply Subtype.ext
    rw [MovingTestSemanticPoint.mapTestAlgebra_source_val]
    exact (congrArg (fun M : NaturalModel S (equationTheory E₀) m =>
      M.val.baseChange g.toRingHom) p.property.1).trans
      (A.val.baseChange_algebraMap g)
  · apply Subtype.ext
    rw [MovingTestSemanticPoint.mapTestAlgebra_target_val]
    exact (congrArg (fun M : NaturalModel S (equationTheory E₁) n =>
      M.val.baseChange g.toRingHom) p.property.2).trans
      (B.val.baseChange_algebraMap g)

variable (boundA : A.val.HasDegreeBounds d₀) (boundB : B.val.HasDegreeBounds d₁)
  (fixedA : FixedPolynomialReduct D.sourceNames.val D.sourceRanks A.val D.data)
  (fixedB : FixedPolynomialReduct D.targetNames.val D.targetRanks B.val D.data)

/-- The strict endpoint equivalence commutes with independent fixed-Hom coefficient transport. -/
theorem movingEndpointSliceEquiv_natural
    (p : MovingEndpointSlice (S := S) E₀ E₁ d₀ d₁ D A B) (g : S →ₐ[R] S') :
    movingEndpointSliceEquiv E₀ E₁ d₀ d₁ D A B boundA boundB fixedA fixedB
        (p.mapTestAlgebra E₀ E₁ d₀ d₁ D A B g) =
      (movingEndpointSliceEquiv E₀ E₁ d₀ d₁ D A B boundA boundB fixedA fixedB p
        ).mapTestAlgebra i A B D.fixedSorts D.fixedRanks g := by
  apply Subtype.ext
  apply Subtype.ext
  apply NaturalLinearStateFamily.matrices_injective
  change (p.val.mapTestAlgebra E₀ E₁ d₀ d₁ D g).change.val.val.matrices =
    (p.val.change.val.val.semanticBaseChange g.toRingHom).matrices
  rw [MovingTestSemanticPoint.mapTestAlgebra_change_matrices,
    NaturalLinearStateFamily.matrices_semanticBaseChange]

/-- The inverse endpoint construction is natural for every coefficient-algebra homomorphism. -/
theorem movingEndpointSliceEquiv_symm_natural
    (H : LinearHomSemanticPoint i A B D.fixedSorts D.fixedRanks S) (g : S →ₐ[R] S') :
    (movingEndpointSliceEquiv E₀ E₁ d₀ d₁ D A B boundA boundB fixedA fixedB).symm
        (H.mapTestAlgebra i A B D.fixedSorts D.fixedRanks g) =
      ((movingEndpointSliceEquiv E₀ E₁ d₀ d₁ D A B boundA boundB fixedA fixedB).symm H
        ).mapTestAlgebra E₀ E₁ d₀ d₁ D A B g := by
  apply (movingEndpointSliceEquiv (S := S') E₀ E₁ d₀ d₁ D A B
    boundA boundB fixedA fixedB).injective
  rw [Equiv.apply_symm_apply, movingEndpointSliceEquiv_natural, Equiv.apply_symm_apply]

/-- Composition of fixed-Hom quotient points agrees with independent moving transport in the slice. -/
theorem linearHomMovingEndpointSliceEquiv_natural
    (q : LinearHomCoordinateRing i A B D.fixedSorts D.fixedRanks →ₐ[R] S)
    (g : S →ₐ[R] S') :
    linearHomMovingEndpointSliceEquiv E₀ E₁ d₀ d₁ D A B boundA boundB fixedA fixedB
        (g.comp q) =
      (linearHomMovingEndpointSliceEquiv E₀ E₁ d₀ d₁ D A B boundA boundB fixedA fixedB q
        ).mapTestAlgebra E₀ E₁ d₀ d₁ D A B g := by
  change (movingEndpointSliceEquiv E₀ E₁ d₀ d₁ D A B boundA boundB fixedA fixedB).symm
    (linearHomPointEquiv i A B D.fixedSorts D.fixedRanks S' (g.comp q)) = _
  rw [linearHomPointEquiv_natural]
  exact movingEndpointSliceEquiv_symm_natural E₀ E₁ d₀ d₁ D A B boundA boundB fixedA fixedB _ g

open CategoryTheory in
/-- Affine fixed-Hom spectrum points commute with independent strict-slice coefficient transport. -/
theorem affineLinearHomMovingEndpointSliceEquiv_natural
    (q : specOver S ⟶ linearHomScheme i A B D.fixedSorts D.fixedRanks)
    (g : S →ₐ[R] S') :
    affineLinearHomMovingEndpointSliceEquiv E₀ E₁ d₀ d₁ D A B boundA boundB fixedA fixedB
        (specOverMap g ≫ q) =
      (affineLinearHomMovingEndpointSliceEquiv E₀ E₁ d₀ d₁ D A B boundA boundB fixedA fixedB q
        ).mapTestAlgebra E₀ E₁ d₀ d₁ D A B g := by
  change (movingEndpointSliceEquiv E₀ E₁ d₀ d₁ D A B boundA boundB fixedA fixedB).symm
    (affineLinearHomPointEquiv i A B D.fixedSorts D.fixedRanks S' (specOverMap g ≫ q)) = _
  rw [affineLinearHomPointEquiv_natural]
  exact movingEndpointSliceEquiv_symm_natural E₀ E₁ d₀ d₁ D A B boundA boundB fixedA fixedB _ g

end SHIGURE.PolynomialRealizations
