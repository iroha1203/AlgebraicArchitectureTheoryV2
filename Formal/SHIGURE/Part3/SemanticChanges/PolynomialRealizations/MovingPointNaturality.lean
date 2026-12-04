import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingSemanticEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingSemanticTransport

/-! # Naturality compares quotient composition with independent semantic transport

Scalar restriction is defined directly on the original models and change,
then reindexed by the actual equality of the two prescribed fixed families.
Both directions of classification commute with every test-algebra map.
-/
universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations
variable {R S S' : Type u} [CommRing R] [CommRing S] [CommRing S']
  [Algebra R S] [Algebra R S']
  {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀)
  (E₁ : I₁ → ActualPolynomialEquation sig₁)
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁)
  (D : MovingFixedData R i m n K ρ)

omit [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial] in
/-- The two-stage prescribed data agree because the test map respects the original base algebra. -/
theorem MovingFixedData.baseChange_algebraMap (g : S →ₐ[R] S') :
    (D.baseChange (algebraMap R S)).baseChange g.toRingHom =
      D.baseChange (algebraMap R S') := by
  apply MovingFixedData.ext
    (D := (D.baseChange (algebraMap R S)).baseChange g.toRingHom)
    (E := D.baseChange (algebraMap R S')) rfl rfl
  exact D.data.baseChange_algebraMap g

namespace MovingTestSemanticPoint

/-- Independently restrict the whole semantic point along an arbitrary test-algebra map. -/
def mapTestAlgebra (p : MovingTestSemanticPoint (S := S) E₀ E₁ d₀ d₁ D)
    (g : S →ₐ[R] S') : MovingTestSemanticPoint (S := S') E₀ E₁ d₀ d₁ D :=
  (p.baseChange g.toRingHom).transport (MovingFixedData.baseChange_algebraMap E₀ E₁ D g)

/-- The transported source is the original whole source family's semantic restriction. -/
@[simp] theorem mapTestAlgebra_source_val
    (p : MovingTestSemanticPoint (S := S) E₀ E₁ d₀ d₁ D) (g : S →ₐ[R] S') :
    (p.mapTestAlgebra E₀ E₁ d₀ d₁ D g).source.val = p.source.val.baseChange g.toRingHom := by
  rw [mapTestAlgebra, MovingSemanticPoint.transport_source_val,
    MovingSemanticPoint.baseChange_source_val]

/-- The target changes independently by the same coefficient restriction. -/
@[simp] theorem mapTestAlgebra_target_val
    (p : MovingTestSemanticPoint (S := S) E₀ E₁ d₀ d₁ D) (g : S →ₐ[R] S') :
    (p.mapTestAlgebra E₀ E₁ d₀ d₁ D g).target.val = p.target.val.baseChange g.toRingHom := by
  rw [mapTestAlgebra, MovingSemanticPoint.transport_target_val,
    MovingSemanticPoint.baseChange_target_val]

/-- Every matrix entry of the independently transported change is mapped by g. -/
@[simp] theorem mapTestAlgebra_change_matrices
    (p : MovingTestSemanticPoint (S := S) E₀ E₁ d₀ d₁ D) (g : S →ₐ[R] S') :
    (p.mapTestAlgebra E₀ E₁ d₀ d₁ D g).change.val.val.matrices =
      p.change.val.val.matrices.map g.toRingHom := by
  rw [mapTestAlgebra, MovingSemanticPoint.transport_change_matrices,
    MovingSemanticPoint.baseChange_change_matrices]

/-- Identity restriction fixes both independent endpoints and the entire change. -/
@[simp] theorem mapTestAlgebra_id
    (p : MovingTestSemanticPoint (S := S) E₀ E₁ d₀ d₁ D) :
    p.mapTestAlgebra E₀ E₁ d₀ d₁ D (AlgHom.id R S) = p := by
  apply MovingSemanticPoint.ext
  · rw [mapTestAlgebra_source_val]
    exact NaturalStructure.baseChange_id _
  · rw [mapTestAlgebra_target_val]
    exact NaturalStructure.baseChange_id _
  · rw [mapTestAlgebra_change_matrices]
    exact StateMatrices.map_id _

/-- Successive coefficient-algebra maps transport the same whole semantic input as their composite. -/
theorem mapTestAlgebra_comp {S'' : Type u} [CommRing S''] [Algebra R S'']
    (p : MovingTestSemanticPoint (S := S) E₀ E₁ d₀ d₁ D)
    (g : S →ₐ[R] S') (h : S' →ₐ[R] S'') :
    (p.mapTestAlgebra E₀ E₁ d₀ d₁ D g).mapTestAlgebra E₀ E₁ d₀ d₁ D h =
      p.mapTestAlgebra E₀ E₁ d₀ d₁ D (h.comp g) := by
  apply MovingSemanticPoint.ext
  · rw [mapTestAlgebra_source_val, mapTestAlgebra_source_val, mapTestAlgebra_source_val,
      NaturalStructure.baseChange_comp]
    rfl
  · rw [mapTestAlgebra_target_val, mapTestAlgebra_target_val, mapTestAlgebra_target_val,
      NaturalStructure.baseChange_comp]
    rfl
  · rw [mapTestAlgebra_change_matrices, mapTestAlgebra_change_matrices,
      mapTestAlgebra_change_matrices, StateMatrices.map_comp]
    rfl

end MovingTestSemanticPoint

/-- Ambient assembly is natural for independently transported source, target and H. -/
theorem movingAmbientSemanticEquiv_natural
    (φ : MovingAmbientSolution E₀ E₁ d₀ d₁ D S) (g : S →ₐ[R] S') :
    movingAmbientSemanticEquiv E₀ E₁ d₀ d₁ D (φ.map E₀ E₁ d₀ d₁ D S g) =
      (movingAmbientSemanticEquiv E₀ E₁ d₀ d₁ D φ).mapTestAlgebra E₀ E₁ d₀ d₁ D g := by
  apply MovingSemanticPoint.ext
  · rw [MovingTestSemanticPoint.mapTestAlgebra_source_val]
    change (movingAmbientPointEquiv d₀ d₁ D S' (g.comp φ.val)).sourceStructure d₀ d₁ D =
      ((movingAmbientPointEquiv d₀ d₁ D S φ.val).sourceStructure d₀ d₁ D).baseChange g.toRingHom
    rw [movingAmbientPointEquiv_naturality, MovingRawPoint.sourceStructure_map]
  · rw [MovingTestSemanticPoint.mapTestAlgebra_target_val]
    change (movingAmbientPointEquiv d₀ d₁ D S' (g.comp φ.val)).targetStructure d₀ d₁ D =
      ((movingAmbientPointEquiv d₀ d₁ D S φ.val).targetStructure d₀ d₁ D).baseChange g.toRingHom
    rw [movingAmbientPointEquiv_naturality, MovingRawPoint.targetStructure_map]
  · rw [MovingTestSemanticPoint.mapTestAlgebra_change_matrices]
    change (movingFixedNaturalChange E₀ E₁ d₀ d₁ D (g.comp φ.val)
      (φ.map E₀ E₁ d₀ d₁ D S g).property).val.val.matrices =
      (movingFixedNaturalChange E₀ E₁ d₀ d₁ D φ.val φ.property).val.val.matrices.map g.toRingHom
    rw [movingFixedNaturalChange_matrices, movingFixedNaturalChange_matrices,
      movingAmbientPointEquiv_naturality]
    rfl

/-- Quotient classification commutes with every coefficient-algebra map, without flatness. -/
theorem movingPointEquiv_natural
    (q : MovingCoordinateRing E₀ E₁ d₀ d₁ D →ₐ[R] S) (g : S →ₐ[R] S') :
    movingPointEquiv E₀ E₁ d₀ d₁ D (g.comp q) =
      (movingPointEquiv E₀ E₁ d₀ d₁ D q).mapTestAlgebra E₀ E₁ d₀ d₁ D g := by
  change movingAmbientSemanticEquiv E₀ E₁ d₀ d₁ D
    (movingQuotientPointEquiv E₀ E₁ d₀ d₁ D S' (g.comp q)) = _
  rw [movingQuotientPointEquiv_natural]
  exact movingAmbientSemanticEquiv_natural E₀ E₁ d₀ d₁ D _ g

/-- Descending independent semantic data is natural in the opposite direction as well. -/
theorem movingPointEquiv_symm_natural
    (p : MovingTestSemanticPoint (S := S) E₀ E₁ d₀ d₁ D) (g : S →ₐ[R] S') :
    (movingPointEquiv E₀ E₁ d₀ d₁ D).symm (p.mapTestAlgebra E₀ E₁ d₀ d₁ D g) =
      g.comp ((movingPointEquiv E₀ E₁ d₀ d₁ D).symm p) := by
  apply (movingPointEquiv E₀ E₁ d₀ d₁ D).injective
  rw [Equiv.apply_symm_apply, movingPointEquiv_natural, Equiv.apply_symm_apply]

end SHIGURE.PolynomialRealizations
