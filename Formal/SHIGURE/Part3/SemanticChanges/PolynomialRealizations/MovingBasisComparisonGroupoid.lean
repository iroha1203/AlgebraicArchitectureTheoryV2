import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingBasisComparisons
import Mathlib.CategoryTheory.Equivalence

/-! # The original comparison groupoid and the basis action groupoid

Implementation notes: composition of original comparisons is composition of
the independent native families. The Hom equivalence identifies those original
composites with multiplication of the basis labels in right-action order.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open CategoryTheory

variable {R : Type u} [CommRing R]

namespace NaturalLinearStateIso

variable {σ : Type u} {m : σ → ℕ}

/-- Compose the independent all-algebra forward maps and reverse the inverse order. -/
def trans (a b : NaturalLinearStateIso R m) : NaturalLinearStateIso R m where
  hom := b.hom.comp a.hom
  inv := a.inv.comp b.inv
  hom_inv_id := by
    apply NaturalLinearStateFamily.ext
    intro S inst alg s x
    change a.inv.app S s (b.inv.app S s (b.hom.app S s (a.hom.app S s x))) = x
    rw [b.inv_hom_apply, a.inv_hom_apply]
  inv_hom_id := by
    apply NaturalLinearStateFamily.ext
    intro S inst alg s x
    change b.hom.app S s (a.hom.app S s (a.inv.app S s (b.inv.app S s x))) = x
    rw [a.hom_inv_apply, b.hom_inv_apply]

end NaturalLinearStateIso

namespace NaturalLinearModelIso

variable {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {m : T.signature.SortType → ℕ} {A B C : NaturalModel R T m}

/-- The independent identity comparison of a lawful natural model. -/
def refl (A : NaturalModel R T m) : NaturalLinearModelIso A A where
  toNaturalLinearStateIso := NaturalLinearStateIso.refl
  total_comm _ _ _ _ _ := rfl
  quantity_comm _ _ _ _ _ := rfl

/-- Compose original primitive equations through the native intermediate model. -/
def trans (a : NaturalLinearModelIso A B) (b : NaturalLinearModelIso B C) :
    NaturalLinearModelIso A C where
  toNaturalLinearStateIso := a.toNaturalLinearStateIso.trans b.toNaturalLinearStateIso
  total_comm S _ _ f xs := by
    change b.hom.app S _ (a.hom.app S _ ((A.evaluate S).obj.total f xs)) = _
    rw [a.total_comm]
    simp only [id_eq]
    rw [b.total_comm]
    rfl
  quantity_comm S _ _ q xs := by
    change b.hom.app S _ (a.hom.app S _ ((A.evaluate S).obj.quantity q xs)) = _
    rw [a.quantity_comm]
    simp only [id_eq]
    rw [b.quantity_comm]
    rfl

/-- Reverse the native isomorphism using the generated inverse primitive equations. -/
def symm (a : NaturalLinearModelIso A B) : NaturalLinearModelIso B A where
  toNaturalLinearStateIso := a.toNaturalLinearStateIso.symm
  total_comm S _ _ := (a.inverseStructureMap S).total_comm
  quantity_comm S _ _ := (a.inverseStructureMap S).quantity_comm

end NaturalLinearModelIso

variable {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} {E₀ : I₀ → ActualPolynomialEquation sig₀}
  {E₁ : I₁ → ActualPolynomialEquation sig₁}
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {a : sig₀.SortType → ℕ} {b : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  {d₀ : PrimitiveDegreeBounds sig₀} {d₁ : PrimitiveDegreeBounds sig₁}
  {D : MovingFixedData R i a b K ρ}

namespace NaturalLinearComparison

variable {p q r : MovingSemanticPoint E₀ E₁ d₀ d₁ D}

/-- Identity comparison retains both original endpoints and the original state map. -/
def refl (p : MovingSemanticPoint E₀ E₁ d₀ d₁ D) : NaturalLinearComparison p p where
  sourceIso := NaturalLinearModelIso.refl p.source
  targetIso := NaturalLinearModelIso.refl p.target
  source_fixed _ _ _ _ _ := rfl
  target_fixed _ _ _ _ _ := rfl
  comm _ _ _ _ _ := rfl

/-- Compose original native comparisons and their squares, before extracting any matrices. -/
def trans (c : NaturalLinearComparison p q) (d : NaturalLinearComparison q r) :
    NaturalLinearComparison p r where
  sourceIso := c.sourceIso.trans d.sourceIso
  targetIso := c.targetIso.trans d.targetIso
  source_fixed S _ _ s x := by
    change d.sourceIso.hom.app S _ (c.sourceIso.hom.app S _ x) = x
    rw [c.source_fixed]
    simp only [id_eq]
    rw [d.source_fixed]
  target_fixed S _ _ s x := by
    change d.targetIso.hom.app S _ (c.targetIso.hom.app S _ x) = x
    rw [c.target_fixed]
    simp only [id_eq]
    rw [d.target_fixed]
  comm S _ _ s x := by
    change r.change.val.val.app S s
      (d.sourceIso.hom.app S s (c.sourceIso.hom.app S s x)) =
      d.targetIso.hom.app S _ (c.targetIso.hom.app S _ (p.change.val.val.app S s x))
    rw [d.comm, c.comm]
    rfl

/-- Reverse the original square using the independent native inverse maps. -/
def symm (c : NaturalLinearComparison p q) : NaturalLinearComparison q p where
  sourceIso := c.sourceIso.symm
  targetIso := c.targetIso.symm
  source_fixed S _ _ s x := by
    change c.sourceIso.inv.app S _ x = x
    calc
      _ = c.sourceIso.inv.app S _ (c.sourceIso.hom.app S _ x) :=
        congrArg (c.sourceIso.inv.app S _) (c.source_fixed S s x).symm
      _ = x := c.sourceIso.toNaturalLinearStateIso.inv_hom_apply S _ x
  target_fixed S _ _ s x := by
    change c.targetIso.inv.app S _ x = x
    calc
      _ = c.targetIso.inv.app S _ (c.targetIso.hom.app S _ x) :=
        congrArg (c.targetIso.inv.app S _) (c.target_fixed S s x).symm
      _ = x := c.targetIso.toNaturalLinearStateIso.inv_hom_apply S _ x
  comm S _ _ s x := by
    have h := congrArg (c.targetIso.inv.app S _) (c.comm S s (c.sourceIso.inv.app S s x))
    simp only [id_eq] at h
    rw [c.sourceIso.toNaturalLinearStateIso.hom_inv_apply,
      c.targetIso.toNaturalLinearStateIso.inv_hom_apply] at h
    exact h.symm

/-- The native identity preserves both isomorphisms of an original comparison. -/
theorem refl_trans (c : NaturalLinearComparison p q) : (refl p).trans c = c := by
  apply ext <;> apply NaturalLinearModelIso.ext <;> rfl

/-- The native identity also acts identically on the target side. -/
theorem trans_refl (c : NaturalLinearComparison p q) : c.trans (refl q) = c := by
  apply ext <;> apply NaturalLinearModelIso.ext <;> rfl

/-- Associativity is the original all-algebra function composition. -/
theorem trans_assoc {s : MovingSemanticPoint E₀ E₁ d₀ d₁ D}
    (c : NaturalLinearComparison p q) (d : NaturalLinearComparison q r)
    (e : NaturalLinearComparison r s) : (c.trans d).trans e = c.trans (d.trans e) := by
  apply ext <;> apply NaturalLinearModelIso.ext <;> rfl

/-- The two independently supplied inverse maps cancel the original comparison. -/
theorem trans_symm (c : NaturalLinearComparison p q) : c.trans c.symm = refl p := by
  apply ext <;> apply NaturalLinearModelIso.ext
  · exact c.sourceIso.toNaturalLinearStateIso.hom_inv_id
  · exact c.sourceIso.toNaturalLinearStateIso.hom_inv_id
  · exact c.targetIso.toNaturalLinearStateIso.hom_inv_id
  · exact c.targetIso.toNaturalLinearStateIso.hom_inv_id

/-- Reverse cancellation of the complete original comparison. -/
theorem symm_trans (c : NaturalLinearComparison p q) : c.symm.trans c = refl q := by
  apply ext <;> apply NaturalLinearModelIso.ext
  · exact c.sourceIso.toNaturalLinearStateIso.inv_hom_id
  · exact c.sourceIso.toNaturalLinearStateIso.inv_hom_id
  · exact c.targetIso.toNaturalLinearStateIso.inv_hom_id
  · exact c.targetIso.toNaturalLinearStateIso.inv_hom_id

/-- The all-Hom correspondence retains the native identity comparison. -/
theorem ofActionWitness_one (p : MovingSemanticPoint E₀ E₁ d₀ d₁ D) :
    ofActionWitness ⟨1, p.changeBasis_one⟩ = refl p := by
  apply ext <;> apply NaturalLinearModelIso.ext
  · rw [ofActionWitness_source_hom]
    exact PolynomialBasisFamily.natural_one
  · rw [ofActionWitness_source_inv]
    exact PolynomialBasisFamily.natural_one
  · rw [ofActionWitness_target_hom]
    exact PolynomialBasisFamily.natural_one
  · rw [ofActionWitness_target_inv]
    exact PolynomialBasisFamily.natural_one

/-- Multiplication of right-action labels preserves the original native composition. -/
theorem ofActionWitness_mul
    (c : {g : MovingBasisGroup D // p.changeBasis g = q})
    (d : {g : MovingBasisGroup D // q.changeBasis g = r}) :
    ofActionWitness ⟨c.val * d.val, by
      rw [← MovingSemanticPoint.changeBasis_mul, c.property, d.property]⟩ =
      (ofActionWitness c).trans (ofActionWitness d) := by
  apply ext <;> apply NaturalLinearModelIso.ext
  · rw [ofActionWitness_source_hom]
    change (c.val.val.1 * d.val.val.1)⁻¹.natural =
      (ofActionWitness d).sourceIso.hom.comp (ofActionWitness c).sourceIso.hom
    rw [ofActionWitness_source_hom, ofActionWitness_source_hom,
      mul_inv_rev, PolynomialBasisFamily.natural_mul]
  · rw [ofActionWitness_source_inv]
    change (c.val.val.1 * d.val.val.1).natural =
      (ofActionWitness c).sourceIso.inv.comp (ofActionWitness d).sourceIso.inv
    rw [ofActionWitness_source_inv, ofActionWitness_source_inv, PolynomialBasisFamily.natural_mul]
  · rw [ofActionWitness_target_hom]
    change (c.val.val.2 * d.val.val.2)⁻¹.natural =
      (ofActionWitness d).targetIso.hom.comp (ofActionWitness c).targetIso.hom
    rw [ofActionWitness_target_hom, ofActionWitness_target_hom,
      mul_inv_rev, PolynomialBasisFamily.natural_mul]
  · rw [ofActionWitness_target_inv]
    change (c.val.val.2 * d.val.val.2).natural =
      (ofActionWitness c).targetIso.inv.comp (ofActionWitness d).targetIso.inv
    rw [ofActionWitness_target_inv, ofActionWitness_target_inv, PolynomialBasisFamily.natural_mul]

end NaturalLinearComparison

/-- Independent based polynomial changes, with their original native comparisons as arrows. -/
structure BasedPolynomialChanges where
  point : MovingSemanticPoint E₀ E₁ d₀ d₁ D

/-- The original comparison equations form a genuine groupoid. -/
instance : Groupoid (BasedPolynomialChanges (E₀ := E₀) (E₁ := E₁)
    (d₀ := d₀) (d₁ := d₁) (D := D)) where
  Hom p q := NaturalLinearComparison p.point q.point
  id p := NaturalLinearComparison.refl p.point
  comp c d := c.trans d
  id_comp := NaturalLinearComparison.refl_trans
  comp_id := NaturalLinearComparison.trans_refl
  assoc := NaturalLinearComparison.trans_assoc
  inv c := c.symm
  inv_comp := NaturalLinearComparison.symm_trans
  comp_inv := NaturalLinearComparison.trans_symm

/-- The same independent objects, presented using arrows of the right basis action. -/
structure MovingBasisActionGroupoid where
  point : MovingSemanticPoint E₀ E₁ d₀ d₁ D

/-- The original basis action gives a groupoid without imposing invertibility on H. -/
instance : Groupoid (MovingBasisActionGroupoid (E₀ := E₀) (E₁ := E₁)
    (d₀ := d₀) (d₁ := d₁) (D := D)) where
  Hom p q := {g : MovingBasisGroup D // p.point.changeBasis g = q.point}
  id p := ⟨1, p.point.changeBasis_one⟩
  comp c d := ⟨c.val * d.val, by rw [← MovingSemanticPoint.changeBasis_mul, c.property, d.property]⟩
  id_comp _ := Subtype.ext (one_mul _)
  comp_id _ := Subtype.ext (mul_one _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  inv {X Y} c := ⟨c.val⁻¹, by
    calc
      Y.point.changeBasis c.val⁻¹ = (X.point.changeBasis c.val).changeBasis c.val⁻¹ :=
        congrArg (fun p => p.changeBasis c.val⁻¹) c.property.symm
      _ = X.point := by
        rw [MovingSemanticPoint.changeBasis_mul, mul_inv_cancel,
          MovingSemanticPoint.changeBasis_one]⟩
  inv_comp _ := Subtype.ext (inv_mul_cancel _)
  comp_inv _ := Subtype.ext (mul_inv_cancel _)

/-- The action presentation maps every arrow to its independent native comparison. -/
def movingBasisActionFunctor :
    MovingBasisActionGroupoid (E₀ := E₀) (E₁ := E₁) (d₀ := d₀) (d₁ := d₁) (D := D) ⥤
      BasedPolynomialChanges (E₀ := E₀) (E₁ := E₁) (d₀ := d₀) (d₁ := d₁) (D := D) where
  obj p := ⟨p.point⟩
  map c := NaturalLinearComparison.ofActionWitness c
  map_id p := NaturalLinearComparison.ofActionWitness_one p.point
  map_comp c d := NaturalLinearComparison.ofActionWitness_mul c d

/-- All native comparisons are recovered by the explicitly constructed Hom equivalence. -/
def movingBasisActionFullyFaithful :
    (movingBasisActionFunctor (D := D) (d₀ := d₀) (d₁ := d₁)).FullyFaithful where
  preimage c := (basisComparisonHomEquiv _ _).symm c
  map_preimage c := (basisComparisonHomEquiv _ _).apply_symm_apply c
  preimage_map c := (basisComparisonHomEquiv _ _).symm_apply_apply c

/-- The whole native comparison groupoid is covered: the independent objects are identical,
and fullness and faithfulness come from the original inverse-family matrix extraction. -/
instance : (movingBasisActionFunctor (D := D) (d₀ := d₀) (d₁ := d₁)).IsEquivalence where
  faithful := movingBasisActionFullyFaithful.faithful
  full := movingBasisActionFullyFaithful.full
  essSurj := ⟨fun p => ⟨⟨p.point⟩, ⟨Iso.refl _⟩⟩⟩

/-- Proposition 7.9(2): the entire independent comparison groupoid is equivalent
to the right-action groupoid of the two endpoint basis families. -/
def basedChangeActionEquivalence :
    MovingBasisActionGroupoid (E₀ := E₀) (E₁ := E₁) (d₀ := d₀) (d₁ := d₁) (D := D) ≌
      BasedPolynomialChanges (E₀ := E₀) (E₁ := E₁) (d₀ := d₀) (d₁ := d₁) (D := D) :=
  movingBasisActionFunctor.asEquivalence

/-- The equivalence's forward map is the original native comparison reconstruction. -/
theorem basedChangeActionEquivalence_functor :
    (basedChangeActionEquivalence (D := D) (d₀ := d₀) (d₁ := d₁)).functor =
      movingBasisActionFunctor := rfl

end SHIGURE.PolynomialRealizations
