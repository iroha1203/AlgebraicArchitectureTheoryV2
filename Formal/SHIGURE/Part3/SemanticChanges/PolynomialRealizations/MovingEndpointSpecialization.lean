import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingSemanticAssembly
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LinearHomScheme
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.RestrictionCoefficientTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedPrimitiveCoefficientTransport

/-! # Strict endpoint specialization of moving semantic points

Proposition 7.9 specializes to theorem 7.8 when the two independently given
models are fixed. Their original degree bounds and full fixed polynomial
reducts construct the reverse map on every test algebra. The correspondence
retains the whole natural linear family and hence every actual model arrow.

## Implementation notes

The slice uses equalities of the original natural models. Only preservation
proofs are transported along these equalities; the family itself is retained.
Composing with the existing quotient and affine spectrum correspondences
classifies all fixed-Hom points in this strict slice.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open CategoryTheory

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀)
  (E₁ : I₁ → ActualPolynomialEquation sig₁)
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁)
  (D : MovingFixedData R i m n K ρ)
  (A : NaturalModel R (equationTheory E₀) m)
  (B : NaturalModel R (equationTheory E₁) n)

/-- Proposition 7.9's strict slice fixes both original models after scalar extension. -/
abbrev MovingEndpointSlice :=
  {p : MovingTestSemanticPoint (S := S) E₀ E₁ d₀ d₁ D //
    p.source = A.baseChange (algebraMap R S) ∧
      p.target = B.baseChange (algebraMap R S)}

/-- Transport primitive preservation to the two specified endpoints, retaining the whole family. -/
def MovingEndpointSlice.toLinearHom
    (p : MovingEndpointSlice (S := S) E₀ E₁ d₀ d₁ D A B) :
    LinearHomSemanticPoint i A B D.fixedSorts D.fixedRanks S := by
  let H : NaturalLinearStateFamily S i.onSort m n := p.val.change.val.val
  have preserved : LinearPreservesAll i p.val.source p.val.target H :=
    p.val.change.val.property
  refine ⟨⟨H, ?_⟩, p.val.change.property⟩
  rw [p.property.1, p.property.2] at preserved
  exact preserved

/-- The endpoint comparison retains the complete original natural linear family. -/
theorem MovingEndpointSlice.toLinearHom_val
    (p : MovingEndpointSlice (S := S) E₀ E₁ d₀ d₁ D A B) :
    (p.toLinearHom E₀ E₁ d₀ d₁ D A B).val.val = p.val.change.val.val := rfl

variable (boundA : A.val.HasDegreeBounds d₀) (boundB : B.val.HasDegreeBounds d₁)
  (fixedA : FixedPolynomialReduct D.sourceNames.val D.sourceRanks A.val D.data)
  (fixedB : FixedPolynomialReduct D.targetNames.val D.targetRanks B.val D.data)

/-- Original model bounds and full reducts construct a moving point from every fixed change. -/
def movingEndpointOfLinearHom
    (H : LinearHomSemanticPoint i A B D.fixedSorts D.fixedRanks S) :
    MovingEndpointSlice (S := S) E₀ E₁ d₀ d₁ D A B := by
  refine ⟨{
    source := A.baseChange (algebraMap R S)
    target := B.baseChange (algebraMap R S)
    sourceBound := NaturalStructure.HasDegreeBounds.baseChange d₀ boundA (algebraMap R S)
    targetBound := NaturalStructure.HasDegreeBounds.baseChange d₁ boundB (algebraMap R S)
    change := H
    sourceFixed := ?_
    targetFixed := ?_ }, rfl, rfl⟩
  · letI : IsEmpty K.Rel := D.relIsEmpty
    letI : IsEmpty K.Partial := D.partialIsEmpty
    exact (fixedPolynomialReduct_iff_actual_reduct D.sourceNames.val D.sourceRanks
      (A.val.baseChange (algebraMap R S)) (D.data.baseChange (algebraMap R S))).1
      (FixedPolynomialReduct.baseChange D.sourceNames.val D.sourceRanks A.val D.data
        fixedA (algebraMap R S))
  · letI : IsEmpty K.Rel := D.relIsEmpty
    letI : IsEmpty K.Partial := D.partialIsEmpty
    exact (fixedPolynomialReduct_iff_actual_reduct D.targetNames.val D.targetRanks
      (B.val.baseChange (algebraMap R S)) (D.data.baseChange (algebraMap R S))).1
      (FixedPolynomialReduct.baseChange D.targetNames.val D.targetRanks B.val D.data
        fixedB (algebraMap R S))

/-- Reconstructing the slice keeps the independent fixed change as an entire natural family. -/
theorem movingEndpointOfLinearHom_change
    (H : LinearHomSemanticPoint i A B D.fixedSorts D.fixedRanks S) :
    (movingEndpointOfLinearHom E₀ E₁ d₀ d₁ D A B boundA boundB fixedA fixedB H
      ).val.change.val.val = H.val.val := rfl

/-- Proposition 7.9 with specified endpoints is exactly theorem 7.8's full semantic Hom. -/
def movingEndpointSliceEquiv :
    MovingEndpointSlice (S := S) E₀ E₁ d₀ d₁ D A B ≃
      LinearHomSemanticPoint i A B D.fixedSorts D.fixedRanks S where
  toFun := MovingEndpointSlice.toLinearHom E₀ E₁ d₀ d₁ D A B
  invFun := movingEndpointOfLinearHom E₀ E₁ d₀ d₁ D A B boundA boundB fixedA fixedB
  left_inv p := by
    apply Subtype.ext
    apply MovingSemanticPoint.ext
    · exact congrArg Subtype.val p.property.1.symm
    · exact congrArg Subtype.val p.property.2.symm
    · rfl
  right_inv H := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- The strict endpoint equivalence reads out the whole original family without a carrier cast. -/
theorem movingEndpointSliceEquiv_val
    (p : MovingEndpointSlice (S := S) E₀ E₁ d₀ d₁ D A B) :
    (movingEndpointSliceEquiv E₀ E₁ d₀ d₁ D A B boundA boundB fixedA fixedB p
      ).val.val = p.val.change.val.val := rfl

/-- Every actual model arrow obtained from the strict slice evaluates its original family. -/
theorem movingEndpointSliceEquiv_toModelHom_apply
    (p : MovingEndpointSlice (S := S) E₀ E₁ d₀ d₁ D A B)
    (U : Type u) [CommRing U] [Algebra S U] (s : sig₀.SortType)
    (x : Fin (m s) → U) :
    (((movingEndpointSliceEquiv E₀ E₁ d₀ d₁ D A B boundA boundB fixedA fixedB p
      ).val).toModelHom U).hom.onSort s x = p.val.change.val.val.app U s x := by
  rw [NaturalLinearPrimitiveChange.toModelHom_apply, movingEndpointSliceEquiv_val]

/-- All fixed-Hom quotient points classify the strict slice of moving semantic points. -/
def linearHomMovingEndpointSliceEquiv :
    (LinearHomCoordinateRing i A B D.fixedSorts D.fixedRanks →ₐ[R] S) ≃
      MovingEndpointSlice (S := S) E₀ E₁ d₀ d₁ D A B :=
  (linearHomPointEquiv i A B D.fixedSorts D.fixedRanks S).trans
    (movingEndpointSliceEquiv E₀ E₁ d₀ d₁ D A B boundA boundB fixedA fixedB).symm

/-- All affine spectrum points of the existing fixed Hom classify the strict endpoint slice. -/
def affineLinearHomMovingEndpointSliceEquiv :
    (specOver S ⟶ linearHomScheme i A B D.fixedSorts D.fixedRanks) ≃
      MovingEndpointSlice (S := S) E₀ E₁ d₀ d₁ D A B :=
  (affineLinearHomPointEquiv i A B D.fixedSorts D.fixedRanks S).trans
    (movingEndpointSliceEquiv E₀ E₁ d₀ d₁ D A B boundA boundB fixedA fixedB).symm

/-- The quotient-to-slice comparison retains the entire fixed-Hom semantic family. -/
theorem linearHomMovingEndpointSliceEquiv_change
    (q : LinearHomCoordinateRing i A B D.fixedSorts D.fixedRanks →ₐ[R] S) :
    (linearHomMovingEndpointSliceEquiv E₀ E₁ d₀ d₁ D A B boundA boundB fixedA fixedB q
      ).val.change.val.val =
      (linearHomPointEquiv i A B D.fixedSorts D.fixedRanks S q).val.val := rfl

/-- The affine spectrum comparison reads the original full fixed-Hom family. -/
theorem affineLinearHomMovingEndpointSliceEquiv_change
    (q : specOver S ⟶ linearHomScheme i A B D.fixedSorts D.fixedRanks) :
    (affineLinearHomMovingEndpointSliceEquiv E₀ E₁ d₀ d₁ D A B boundA boundB fixedA fixedB q
      ).val.change.val.val =
      (affineLinearHomPointEquiv i A B D.fixedSorts D.fixedRanks S q).val.val := rfl

end SHIGURE.PolynomialRealizations
