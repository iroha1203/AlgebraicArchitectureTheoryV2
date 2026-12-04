import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingSemanticPoints
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FixedLinearPrimitiveChanges
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedPrimitiveCoefficientTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.RestrictionCoefficientTransport

/-! # Independent transport of moving semantic points

Every ring homomorphism transports the independently supplied models, their
degree bounds and their original fixed natural change. The actual fixed reducts
are recovered from their transported coefficient equations. Identity and
composition use explicit equalities of the prescribed fixed data.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

variable {S : Type u} [CommRing S] {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} {E₀ : I₀ → ActualPolynomialEquation sig₀}
  {E₁ : I₁ → ActualPolynomialEquation sig₁}
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  {d₀ : PrimitiveDegreeBounds sig₀} {d₁ : PrimitiveDegreeBounds sig₁}
  {D : MovingFixedData S i m n K ρ}

namespace MovingFixedData

omit [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial] in
/-- Identity coefficient transport retains the original prescribed fixed data. -/
@[simp] theorem baseChange_id (D : MovingFixedData S i m n K ρ) :
    D.baseChange (RingHom.id S) = D := by
  apply MovingFixedData.ext rfl rfl
  exact D.data.baseChange_id

omit [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial] in
/-- Two changes of fixed primitive coefficients equal their composite transport. -/
theorem baseChange_comp {S' S'' : Type u} [CommRing S'] [CommRing S'']
    (D : MovingFixedData S i m n K ρ) (f : S →+* S') (g : S' →+* S'') :
    (D.baseChange f).baseChange g = D.baseChange (g.comp f) := by
  apply MovingFixedData.ext rfl rfl
  exact D.data.baseChange_comp f g

end MovingFixedData

namespace MovingSemanticPoint

/-- Reindex a semantic point along an explicit equality of the prescribed data. -/
def transport {D' : MovingFixedData S i m n K ρ}
    (p : MovingSemanticPoint E₀ E₁ d₀ d₁ D) (h : D = D') :
    MovingSemanticPoint E₀ E₁ d₀ d₁ D' := h ▸ p

/-- Reindexing fixed data retains the entire original source structure. -/
@[simp] theorem transport_source_val {D' : MovingFixedData S i m n K ρ}
    (p : MovingSemanticPoint E₀ E₁ d₀ d₁ D) (h : D = D') :
    (p.transport h).source.val = p.source.val := by
  cases h
  rfl

/-- Reindexing fixed data retains the entire original target structure. -/
@[simp] theorem transport_target_val {D' : MovingFixedData S i m n K ρ}
    (p : MovingSemanticPoint E₀ E₁ d₀ d₁ D) (h : D = D') :
    (p.transport h).target.val = p.target.val := by
  cases h
  rfl

/-- The complete matrix family is unchanged by equality transport of fixed data. -/
@[simp] theorem transport_change_matrices {D' : MovingFixedData S i m n K ρ}
    (p : MovingSemanticPoint E₀ E₁ d₀ d₁ D) (h : D = D') :
    (p.transport h).change.val.val.matrices = p.change.val.val.matrices := by
  cases h
  rfl

/-- Independently transport both models and the change along any coefficient ring map. -/
def baseChange {S' : Type u} [CommRing S']
    (p : MovingSemanticPoint E₀ E₁ d₀ d₁ D) (f : S →+* S') :
    MovingSemanticPoint E₀ E₁ d₀ d₁ (D.baseChange f) where
  source := p.source.baseChange f
  target := p.target.baseChange f
  sourceBound := NaturalStructure.HasDegreeBounds.baseChange d₀ p.sourceBound f
  targetBound := NaturalStructure.HasDegreeBounds.baseChange d₁ p.targetBound f
  change := p.change.baseChange f
  sourceFixed := by
    letI : IsEmpty K.Rel := (D.baseChange f).relIsEmpty
    letI : IsEmpty K.Partial := (D.baseChange f).partialIsEmpty
    exact ((p.source.baseChange f).fixedPolynomialReduct_iff_actual_reduct
      (D.baseChange f).sourceNames (D.baseChange f).sourceRanks
      (D.baseChange f).data).1 (FixedPolynomialReduct.baseChange D.sourceNames.val
        D.sourceRanks p.source.val D.data p.source_fixedPolynomialReduct f)
  targetFixed := by
    letI : IsEmpty K.Rel := (D.baseChange f).relIsEmpty
    letI : IsEmpty K.Partial := (D.baseChange f).partialIsEmpty
    exact ((p.target.baseChange f).fixedPolynomialReduct_iff_actual_reduct
      (D.baseChange f).targetNames (D.baseChange f).targetRanks
      (D.baseChange f).data).1 (FixedPolynomialReduct.baseChange D.targetNames.val
        D.targetRanks p.target.val D.data p.target_fixedPolynomialReduct f)

/-- The complete transported source is the original model's semantic base change. -/
@[simp] theorem baseChange_source_val {S' : Type u} [CommRing S']
    (p : MovingSemanticPoint E₀ E₁ d₀ d₁ D) (f : S →+* S') :
    (p.baseChange f).source.val = p.source.val.baseChange f := rfl

/-- The complete transported target is its independently supplied semantic base change. -/
@[simp] theorem baseChange_target_val {S' : Type u} [CommRing S']
    (p : MovingSemanticPoint E₀ E₁ d₀ d₁ D) (f : S →+* S') :
    (p.baseChange f).target.val = p.target.val.baseChange f := rfl

/-- Transport retains the original all-algebra change on restricted scalar algebras. -/
@[simp] theorem baseChange_change_family {S' : Type u} [CommRing S']
    (p : MovingSemanticPoint E₀ E₁ d₀ d₁ D) (f : S →+* S') :
    (p.baseChange f).change.val.val = p.change.val.val.semanticBaseChange f := rfl

/-- Every transported matrix entry is obtained by the given ring homomorphism. -/
@[simp] theorem baseChange_change_matrices {S' : Type u} [CommRing S']
    (p : MovingSemanticPoint E₀ E₁ d₀ d₁ D) (f : S →+* S') :
    (p.baseChange f).change.val.val.matrices = p.change.val.val.matrices.map f :=
  p.change.val.val.matrices_semanticBaseChange f

/-- Source transport evaluates to the entire original actual model on restricted scalars. -/
theorem baseChange_source_evaluate {S' : Type u} [CommRing S']
    (p : MovingSemanticPoint E₀ E₁ d₀ d₁ D) (f : S →+* S')
    (U : Type u) [CommRing U] [Algebra S' U] :
    letI : Algebra S U := Algebra.compHom U f
    (p.baseChange f).source.evaluate U = p.source.evaluate U := rfl

/-- Target transport evaluates to the original actual target over every restricted algebra. -/
theorem baseChange_target_evaluate {S' : Type u} [CommRing S']
    (p : MovingSemanticPoint E₀ E₁ d₀ d₁ D) (f : S →+* S')
    (U : Type u) [CommRing U] [Algebra S' U] :
    letI : Algebra S U := Algebra.compHom U f
    (p.baseChange f).target.evaluate U = p.target.evaluate U := rfl

/-- The actual Part I arrow retains the original all-algebra carrier map after transport. -/
theorem baseChange_toModelHom_apply {S' : Type u} [CommRing S']
    (p : MovingSemanticPoint E₀ E₁ d₀ d₁ D) (f : S →+* S')
    (U : Type u) [CommRing U] [Algebra S' U] (s : sig₀.SortType)
    (x : Fin (m s) → U) :
    letI : Algebra S U := Algebra.compHom U f
    ((p.baseChange f).change.val.toModelHom U).hom.onSort s x =
      p.change.val.val.app U s x := rfl

/-- Identity transport returns the whole independent semantic point after fixed-data reindexing. -/
theorem baseChange_id (p : MovingSemanticPoint E₀ E₁ d₀ d₁ D) :
    (p.baseChange (RingHom.id S)).transport D.baseChange_id = p := by
  apply MovingSemanticPoint.ext
  · rw [transport_source_val, baseChange_source_val, NaturalStructure.baseChange_id]
  · rw [transport_target_val, baseChange_target_val, NaturalStructure.baseChange_id]
  · rw [transport_change_matrices, baseChange_change_matrices, StateMatrices.map_id]

/-- Successive arbitrary ring maps transport the same complete point as their composite. -/
theorem baseChange_comp {S' S'' : Type u} [CommRing S'] [CommRing S'']
    (p : MovingSemanticPoint E₀ E₁ d₀ d₁ D) (f : S →+* S') (g : S' →+* S'') :
    ((p.baseChange f).baseChange g).transport (D.baseChange_comp f g) =
      p.baseChange (g.comp f) := by
  apply MovingSemanticPoint.ext
  · rw [transport_source_val, baseChange_source_val, baseChange_source_val,
      baseChange_source_val, NaturalStructure.baseChange_comp]
  · rw [transport_target_val, baseChange_target_val, baseChange_target_val,
      baseChange_target_val, NaturalStructure.baseChange_comp]
  · rw [transport_change_matrices, baseChange_change_matrices, baseChange_change_matrices,
      baseChange_change_matrices, StateMatrices.map_comp]

end MovingSemanticPoint
end SHIGURE.PolynomialRealizations
