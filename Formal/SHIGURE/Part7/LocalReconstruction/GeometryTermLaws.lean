import Formal.SHIGURE.Part7.LocalReconstruction.GeometryLaws
import Formal.SHIGURE.Part7.LocalReconstruction.LocalObjects
import Formal.SHIGURE.Part1.Chapter1Examples

/-! # Term evaluations from the primitive tables of Theorem 22.2 (Example 22.2b)

## Implementation notes

The unrestricted named syntax of a geometry record permits arbitrary
input types. For the Part 1 syntax, evaluate every term and input
formula from the primitive graph bits. Both sides of a law need an
actual common output. This includes a law comparing a partial term
with itself, even in the empty context.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Geometry

/-- A family of equations with possibly different contexts and result sorts. -/
structure TermPlan (σ : Signature.{u}) (I : Type u) where
  /-- Variable sorts. -/
  vars : I → List σ.SortType
  /-- Common result sort of the two terms. -/
  sort : I → σ.SortType
  /-- Formula specifying the tested assignments. -/
  guard : ∀ i, Formula σ (vars i)
  /-- Left term. -/
  lhs : ∀ i, Term σ (vars i) (sort i)
  /-- Right term. -/
  rhs : ∀ i, Term σ (vars i) (sort i)
  /-- Declared role of the equation. -/
  role : I → Role

namespace TermPlan

variable {σ : Signature.{u}} {I : Type u} (P : TermPlan σ I)
  {X : σ.SortType → Type u} (a : Primitive (σ := σ) X)

/-- The actual conditioned equality of Part 1. -/
def law (i : I) : Law σ :=
  ⟨P.vars i, P.guard i, .termEq (P.lhs i) (P.rhs i)⟩

/-- Every term in the declared context is available for a query.
This specialization uses an inert detector and no quantity or axis indices. -/
def names (X : σ.SortType → Type u) : LawTypes.{u} where
  Index := I
  Input i := Assignment X (P.vars i)
  Term i := SHIGURE.Term σ (P.vars i) (P.sort i)
  Result i := X (P.sort i)
  Detector _ := ULift.{u} Unit
  Quantity := ULift.{u} Empty
  Value _ := ULift.{u} Empty
  Predicate := ULift.{u} Empty
  Axis := ULift.{u} Empty
  Coordinate _ := ULift.{u} Empty

/-- Evaluation is the recursion on the primitive graphs, before assembly. -/
def equations : Equations (P.names X) where
  role := P.role
  sides i := (P.lhs i, P.rhs i)
  specified i := a.holds (P.guard i)
  eval _ t := a.evaluates t
  detector _ := ⟨()⟩
  detects _ _ _ := False

/-- Every evaluation bit agrees with the Part 1 semantics of the assembled structure. -/
theorem evaluation_iff (h : a.Valid) (i : I) (t : Term σ (P.vars i) (P.sort i))
    (x : Assignment X (P.vars i)) (y : X (P.sort i)) :
    (P.equations a).eval i t x y ↔ t.Evaluates (a.assemble h) x y :=
  a.evaluates_assemble h t x y

/-- The designated inputs are precisely those satisfying the assembled guard. -/
theorem specified_iff (h : a.Valid) (i : I) (x : Assignment X (P.vars i)) :
    (P.equations a).specified i x ↔ (P.guard i).Holds (a.assemble h) x :=
  a.holds_assemble h _ _

/-- For any actual primitive tables, validity in the third layer is exactly
satisfaction of all the original guarded term equalities. -/
theorem valid_iff (h : a.Valid) :
    (P.equations a).Valid ↔ ∀ i, (P.law i).Holds (a.assemble h) := by
  have eq (i : I) (x : Assignment X (P.vars i)) :
      (P.law i).conclusion.Holds (a.assemble h) x ↔
      ∃ y, (P.equations a).eval i (P.lhs i) x y ∧
        (P.equations a).eval i (P.rhs i) x y := by
    change (Formula.termEq (P.lhs i) (P.rhs i)).Holds _ _ ↔ _
    simp only [Formula.holds_termEq, Term.mem_eval_iff, P.evaluation_iff a h]
    rfl
  constructor
  · intro v i
    apply (Law.holds_iff _ _).mpr
    exact fun x hx => (eq i x).mpr (v.holds i x ((P.specified_iff a h i x).mpr hx))
  · intro H
    refine ⟨?_, ?_⟩
    · intro i t x y z hy hz
      exact Term.evaluates_unique (a.assemble h) t x
        ((P.evaluation_iff a h i t x y).mp hy) ((P.evaluation_iff a h i t x z).mp hz)
    · intro i x hx
      exact (eq i x).mp (Law.holds_at (H i) ((P.specified_iff a h i x).mp hx))

/-- The variable on both sides, tested at every assignment including on infinite carriers. -/
def variablePlan (σ : Signature.{u}) (s : σ.SortType) : TermPlan σ (ULift.{u} Unit) :=
  ⟨fun _ => [s], fun _ => s, fun _ => .truth, fun _ => .var .here,
    fun _ => .var .here, fun _ => .required⟩

/-- Every valid primitive table supplies a common result for the variable law. -/
theorem variable_valid (s : σ.SortType) (h : a.Valid) :
    ((variablePlan σ s).equations a).Valid := by
  rw [valid_iff _ _ h]
  intro i
  change (Law.equality (Γ := [s]) (s := s) (.var .here) (.var .here)).Holds _
  exact (Law.holds_equality_iff _ _ _).mpr fun e => ⟨e .here, rfl, rfl⟩

open Chapter1.Partial

/-- The same nullary partial operation on both sides, with an arbitrary guard. -/
def missingPlan (p : Formula signature []) : TermPlan signature Unit :=
  ⟨fun _ => [], fun _ => (), fun _ => p, fun _ => missing, fun _ => missing,
    fun _ => .required⟩

/-- With an empty input locus there is no obligation. At the empty assignment
the undefined term has no common output with itself. -/
theorem missing_pair :
    ((missingPlan .falsehood).equations (Primitive.read (undefinedStructure Bool))).Valid ∧
    ¬ ((missingPlan .truth).equations (Primitive.read (undefinedStructure Bool))).Valid := by
  constructor
  · rw [valid_iff _ _ (Primitive.valid_read _), Primitive.assemble_read]
    exact fun _ _ h => False.elim h
  · intro h
    obtain ⟨y, hy, _⟩ := h.holds () Assignment.empty trivial
    exact missing_no_value Bool Assignment.empty y
      ((Primitive.evaluates_read _ (missing (Γ := [])) _ _).mp hy)

end TermPlan

end SHIGURE.Reconstruction.Geometry
