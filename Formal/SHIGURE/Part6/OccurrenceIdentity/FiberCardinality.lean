import Formal.SHIGURE.Part6.OccurrenceIdentity.ProductReadings
import Mathlib.SetTheory.Cardinal.Basic

/-! # Cardinality of the attribute in one sort (Theorems 17.10 and 17.11)

## Implementation notes

A quotient is taken separately on each fiber over the actual image. A
separating attribute need not be constant on classes, so the lower bound
uses one representative per class. In the reverse direction we choose an
embedding for each fiber into the same set. The construction does not need
a default value when the image is empty.
-/

namespace SHIGURE.Occurrence

open Cardinal
universe u
variable {X W U : Type u} (p : X → W) (θ : Setoid X)

/-- The quotient of one fiber by the restriction of the given identification. -/
abbrev FiberClasses (w : W) :=
  Quotient (Setoid.comap (fun x : { x // p x = w } => x.1) θ)

/-- Equation (17.5), also used with an arbitrary sound family in Theorem 17.11. -/
noncomputable def capacity : Cardinal.{u} :=
  ⨆ w : Set.range p, #(FiberClasses p θ w.1)

/-- The empty image gives cardinal zero in Equation (17.5). -/
theorem capacity_empty [IsEmpty X] : capacity p θ = 0 := by
  letI : IsEmpty (Set.range p) := ⟨fun w => w.property.elim fun x _ => isEmptyElim x⟩
  exact Cardinal.iSup_of_empty _

/-- The common cardinal dominates the size of every nonempty fiber quotient. -/
theorem fiber_le_capacity (w : Set.range p) : #(FiberClasses p θ w.1) ≤ capacity p θ :=
  le_ciSup (Cardinal.bddAbove_range (fun z : Set.range p => #(FiberClasses p θ z.1))) w

/-- A lower bound even for attributes that split some classes in the same fiber. -/
theorem capacity_le (a : X → U) (h : joint p a ≤ θ) : capacity p θ ≤ #U := by
  refine ciSup_le' fun w => Cardinal.mk_le_of_injective
    (f := fun z : FiberClasses p θ w.1 => a z.out.1) ?_
  intro i j e
  have rel : θ.r i.out.1 j.out.1 :=
    h ((joint_iff _ _ _ _).mpr ⟨i.out.2.trans j.out.2.symm, e⟩)
  have eij : Quotient.mk _ i.out = (Quotient.mk _ j.out : FiberClasses p θ w.1) := by
    apply Quotient.sound
    exact rel
  exact i.out_eq.symm.trans (eij.trans j.out_eq)

/-- Choice in Theorem 17.10, one fiber embedding at a time. -/
noncomputable def fiberEmbedding (w : Set.range p) :
    FiberClasses p θ w.1 ↪ (capacity p θ).out :=
  Classical.choice ((Cardinal.le_def _ _).mp
    ((fiber_le_capacity p θ w).trans_eq (Cardinal.mk_out _).symm))

/-- Assign a code to the class of the given occurrence in its own fiber. -/
noncomputable def attributeCode (x : X) : (capacity p θ).out :=
  fiberEmbedding p θ ⟨p x, x, rfl⟩ (Quotient.mk _ ⟨x, rfl⟩)

/-- Evaluate a code in a specified fiber, removing the dependency on its presentation. -/
theorem code_in_fiber (w : Set.range p) (x : X) (h : p x = w.1) :
    attributeCode p θ x = fiberEmbedding p θ w (Quotient.mk _ ⟨x, h⟩) := by
  rcases w with ⟨w, hw⟩
  change p x = w at h
  subst w
  rfl

/-- Theorem 17.10, the joint kernel is exactly the intersection in (17.5). -/
theorem joint_attributeCode : joint p (attributeCode p θ) = Setoid.ker p ⊓ θ := by
  apply Setoid.ext
  intro x y
  rw [joint_iff]
  change _ ↔ p x = p y ∧ θ.r x y
  apply and_congr_right
  intro e
  let w : Set.range p := ⟨p y, y, rfl⟩
  rw [code_in_fiber p θ w x e, code_in_fiber p θ w y rfl,
    (fiberEmbedding p θ w).injective.eq_iff]
  constructor
  · intro h
    have hh := Quotient.exact h
    exact hh
  · intro h
    apply Quotient.sound
    exact h

/-- Theorem 17.11, the same code realizes any identification preserving p. -/
theorem joint_attributeCode_eq (h : θ ≤ Setoid.ker p) :
    joint p (attributeCode p θ) = θ :=
  (joint_attributeCode p θ).trans (inf_eq_right.mpr h)

end SHIGURE.Occurrence
