import Formal.SHIGURE.Part6.RepairObservation.Conservation.Image
import Formal.SHIGURE.Part6.RepairObservation.Linear.Equation

/-! # The decision projection as an affine correction problem

## Implementation notes

The promised input is a defect in the full image. The signed input
operator is therefore minus the inclusion into the relative face space.
Passing to the range of the direction removes the unused ambient classes.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation
open CategoryTheory Quiver Freeze
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) {R : Selection p q X} (S : Set L.Candidate)
variable (k : Type o) [Field k] [∀ x, Module k (R.A x)]
  (lin : ∀ (e : Edge V) (r : k) (a : R.A e.1), R.edgeRho e (r • a) = r • R.edgeRho e a)

/-- Equality of zero tests identifies the actual images, even when the
two ambient obstruction spaces are different. -/
def compareRanges {F A B C : Type*} [Field F] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module F A] [Module F B] [Module F C]
    (f : A →ₗ[F] B) (g : A →ₗ[F] C) (h : ∀ x, f x = 0 ↔ g x = 0) :
    f.range ≃ₗ[F] g.range :=
  compare f.rangeRestrict g.rangeRestrict f.surjective_rangeRestrict
    g.surjective_rangeRestrict fun x => by
      rw [Subtype.ext_iff, Subtype.ext_iff]
      exact h x

/-- The comparison uses the same input on each side. -/
theorem compareRanges_apply {F A B C : Type*} [Field F] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module F A] [Module F B] [Module F C]
    (f : A →ₗ[F] B) (g : A →ₗ[F] C) (h : ∀ x, f x = 0 ↔ g x = 0) (x : A) :
    compareRanges f g h (f.rangeRestrict x) = g.rangeRestrict x :=
  compare_apply f.rangeRestrict g.rangeRestrict _ _ _ x

/-- The actual correction equation with the promised defect as unknown input. -/
def equation : Correction k (edgeD L k lin Set.univ).range
    (edges L (R := R) k S) (Space.G2 k L.P R) where
  D := edgeD L k lin S
  B := -(edgeD L k lin Set.univ).range.subtype
  b := 0

/-- The right hand side is exactly the negative defect. -/
theorem equation_rhs (x : (edgeD L k lin Set.univ).range) :
    (equation L S k lin).rhs x = -x.val := zero_add _

/-- Solvability over the promised input space tests the native quotient. -/
theorem equation_solvable_iff (x : (edgeD L k lin Set.univ).range) :
    (equation L S k lin).Solvable x ↔ decision L S k lin x = 0 := by
  rw [Correction.Solvable, equation_rhs, decision_repair_iff]
  rfl

/-- A solvable starting input for the adaptive rank bound. -/
theorem equation_solvable_zero : (equation L S k lin).Solvable 0 :=
  (equation_solvable_iff L S k lin 0).mpr (decision_zero L S k lin)

/-- The obstruction direction and the decision projection have the same kernel. -/
theorem direction_zero_iff (x : (edgeD L k lin Set.univ).range) :
    (equation L S k lin).direction x = 0 ↔ decision L S k lin x = 0 := by
  rw [Correction.direction_eq_zero, decision_zero_iff]
  exact Submodule.neg_mem_iff _

/-- Identify the actual input direction image in (21.13) with the decision image. -/
def equation_direction :
    (equation L S k lin).direction.range ≃ₗ[k] (decision L S k lin).range :=
  compareRanges (F := k) (A := ↥(edgeD L k lin Set.univ).range)
    (B := (Space.G2 k L.P R ⧸ (equation L S k lin).D.range)) (C := Obstruction L S k lin)
    (equation L S k lin).direction (decision L S k lin) (direction_zero_iff L S k lin)

end SHIGURE.Ariadne.Conservation
