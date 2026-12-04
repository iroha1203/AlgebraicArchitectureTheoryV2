import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingSemanticPoints
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingQuotientPoints

/-! # Assemble semantic models and extract their independent coordinates

Forward assembly uses Laws proved by the ideal. Reverse extraction reads
bounded coefficients from the original models and the complete matrix from
the original change. All three independent families are retained.
-/
universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀)
  (E₁ : I₁ → ActualPolynomialEquation sig₁)
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁)
  (D : MovingFixedData R i m n K ρ)

/-- Test-algebra semantics use the independently scalar-extended prescribed fixed data. -/
abbrev MovingTestSemanticPoint :=
  MovingSemanticPoint E₀ E₁ d₀ d₁ (D.baseChange (algebraMap R S))

/-- An actual ideal solution supplies both Lawful models, fixed reducts and their original change. -/
def movingSemanticOfAmbient (φ : MovingAmbientSolution E₀ E₁ d₀ d₁ D S) :
    MovingTestSemanticPoint (S := S) E₀ E₁ d₀ d₁ D where
  source := movingSourceModel E₀ E₁ d₀ d₁ D φ.val φ.property
  target := movingTargetModel E₀ E₁ d₀ d₁ D φ.val φ.property
  sourceBound := movingSourceModel_hasDegreeBounds E₀ E₁ d₀ d₁ D φ.val φ.property
  targetBound := movingTargetModel_hasDegreeBounds E₀ E₁ d₀ d₁ D φ.val φ.property
  change := movingFixedNaturalChange E₀ E₁ d₀ d₁ D φ.val φ.property
  sourceFixed := by
    letI : IsEmpty K.Rel := D.relIsEmpty
    letI : IsEmpty K.Partial := D.partialIsEmpty
    exact ((movingChangeIdeal_le_ker_iff_actual E₀ E₁ d₀ d₁ D φ.val).1 φ.property).2.2.2.1
  targetFixed := by
    letI : IsEmpty K.Rel := D.relIsEmpty
    letI : IsEmpty K.Partial := D.partialIsEmpty
    exact ((movingChangeIdeal_le_ker_iff_actual E₀ E₁ d₀ d₁ D φ.val).1 φ.property).2.2.2.2

namespace MovingTestSemanticPoint

/-- Extract both bounded arrays and H from independently supplied semantic data. -/
def rawPoint (p : MovingTestSemanticPoint (S := S) E₀ E₁ d₀ d₁ D) :
    MovingRawPoint d₀ d₁ D S :=
  ⟨(boundedPrimitivePolynomialEquiv d₀).symm ⟨p.source.val, p.sourceBound⟩,
    (boundedPrimitivePolynomialEquiv d₁).symm ⟨p.target.val, p.targetBound⟩,
    ⟨p.change.val.val.matrices,
      (fixesSharedSorts_iff_fixedMatrices D.fixedSorts D.fixedRanks _).1 p.change.property⟩⟩

/-- Reverse coefficient extraction recovers the entire original source family. -/
theorem rawPoint_source (p : MovingTestSemanticPoint (S := S) E₀ E₁ d₀ d₁ D) :
    (p.rawPoint E₀ E₁ d₀ d₁ D).sourceStructure d₀ d₁ D = p.source.val :=
  congrArg Subtype.val ((boundedPrimitivePolynomialEquiv d₀).apply_symm_apply
    ⟨p.source.val, p.sourceBound⟩)

/-- The independent target is recovered by its own coefficient correspondence. -/
theorem rawPoint_target (p : MovingTestSemanticPoint (S := S) E₀ E₁ d₀ d₁ D) :
    (p.rawPoint E₀ E₁ d₀ d₁ D).targetStructure d₀ d₁ D = p.target.val :=
  congrArg Subtype.val ((boundedPrimitivePolynomialEquiv d₁).apply_symm_apply
    ⟨p.target.val, p.targetBound⟩)

/-- Reassembling the extracted complete matrix recovers the whole original change family. -/
theorem rawPoint_change (p : MovingTestSemanticPoint (S := S) E₀ E₁ d₀ d₁ D) :
    (p.rawPoint E₀ E₁ d₀ d₁ D).2.2.val.toNatural = p.change.val.val :=
  NaturalLinearStateFamily.toNatural_matrices _

/-- Extract an ambient algebra map from independent semantic inputs. -/
def ambientMap (p : MovingTestSemanticPoint (S := S) E₀ E₁ d₀ d₁ D) :
    MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts →ₐ[R] S :=
  (movingAmbientPointEquiv d₀ d₁ D S).symm (p.rawPoint E₀ E₁ d₀ d₁ D)

/-- The extracted ambient map reads exactly the independent raw point. -/
theorem ambientMap_recovers (p : MovingTestSemanticPoint (S := S) E₀ E₁ d₀ d₁ D) :
    movingAmbientPointEquiv d₀ d₁ D S (p.ambientMap E₀ E₁ d₀ d₁ D) =
      p.rawPoint E₀ E₁ d₀ d₁ D :=
  (movingAmbientPointEquiv d₀ d₁ D S).apply_symm_apply _

/-- Original semantic Laws, preservation and actual reducts prove annihilation of the ideal. -/
theorem ambientMap_kills_ideal (p : MovingTestSemanticPoint (S := S) E₀ E₁ d₀ d₁ D) :
    movingChangeIdeal E₀ E₁ d₀ d₁ D ≤ RingHom.ker (p.ambientMap E₀ E₁ d₀ d₁ D).toRingHom := by
  letI : IsEmpty K.Rel := D.relIsEmpty
  letI : IsEmpty K.Partial := D.partialIsEmpty
  apply (movingChangeIdeal_le_ker_iff_actual E₀ E₁ d₀ d₁ D _).2
  rw [ambientMap_recovers, rawPoint_source, rawPoint_target, rawPoint_change]
  exact ⟨p.source.property, p.target.property,
    (structureLinearPreservesAll_models_iff i p.source p.target p.change.val.val).2
      p.change.val.property, p.sourceFixed, p.targetFixed⟩

/-- Every independently supplied semantic point descends to an actual ambient solution. -/
def ambientSolution (p : MovingTestSemanticPoint (S := S) E₀ E₁ d₀ d₁ D) :
    MovingAmbientSolution E₀ E₁ d₀ d₁ D S :=
  ⟨p.ambientMap E₀ E₁ d₀ d₁ D, p.ambientMap_kills_ideal E₀ E₁ d₀ d₁ D⟩

end MovingTestSemanticPoint
end SHIGURE.PolynomialRealizations
