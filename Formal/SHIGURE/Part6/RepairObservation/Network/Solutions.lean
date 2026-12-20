import Formal.SHIGURE.Part6.RepairObservation.Network.Equation
import Formal.SHIGURE.Part6.RepairObservation.Network.Linear
import Formal.SHIGURE.Part4.Ariadne.RepairRecovery

/-! # Equations and physical repair objects in Proposition 21.2

## Implementation notes

Use the action on the fiber of the same linear map at each input. All
support conditions are in the domain of that map. The comparison with
Theorem 11.5 keeps each coordinate on the nose. In particular its inverse
reads the ratio of the two actual lifts, even for an empty permission set.
-/

noncomputable section
namespace SHIGURE.Ariadne.InputFamily
open CategoryTheory Quiver
universe o a u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  {P : Type a} (F : InputFamily P K p q X) (L : Layout K)
  (k : Type o) [Field k] [AddCommGroup P] [Module k P]
  [∀ x, Module k ((F.op 0).A x)]
  (lin : ∀ (e : Edge V) (r : k) (b : (F.op 0).A e.1),
    (F.op 0).edgeRho e (r • b) = r • (F.op 0).edgeRho e b)
  (same : ∀ (v : P) (e : Edge V) (b : (F.op 0).A e.1),
    (F.op v).edgeRho e b = (F.op 0).edgeRho e b)
  (C : P →ₗ[k] (F.op 0).C2 K)
  (fixed : ∀ v, L.P.Fixed (F.frame v))
  (aff : ∀ v, (F.frame v).delta = (F.frame 0).delta + C v)
  (S : Set L.Candidate) (v : P)
open Freeze EquationAction

/-- The solution groupoid of (21.1). Its action is by the full inverse
image of the permitted corrections under the vertex differential. -/
abbrev Solutions :=
  EquationAction.Fiber (edgeD L k lin S) (vertexD L k lin S)
    (F.differential_vertex L k lin S) (F.rhs L k C fixed aff v)

local notation "Ω" => F.Solutions L k lin C fixed aff S v

/-- At any input, equation (21.1) picks out precisely the edge cochains
of the native solution groupoid. -/
def solutionsEquiv : Ω ≃ Solution (F.frame v) L S where
  toFun x := ⟨⟨(value x).val, (value x).property⟩,
    (F.equation_iff L k lin same C fixed aff S v (value x)).mp
    (equation x)⟩
  invFun y := points (edgeD L k lin S) (vertexD L k lin S) _ _
    ⟨y.h, (F.equation_iff L k lin same C fixed aff S v y.h).mpr
    y.equation⟩
  left_inv _ := value_injective rfl
  right_inv _ := Solution.ext rfl

local notation "η" => F.solutionsEquiv L k lin same C fixed aff S v

/-- The native realization uses the exact computed correction. -/
theorem solutionsEquiv_h (x : Ω) : (η x).h.val = (value x).val := rfl

/-- The inverse comparison preserves the scoped edge array. -/
theorem solutionsEquiv_symm_value (y : Solution (F.frame v) L S) :
    (value ((η).symm y)).val = y.h.val := rfl

/-- Proposition 21.2 on objects. Every actual repair is attained exactly once. -/
def repairObjects : Ω ≃ Repair (F.frame v) L S :=
  (η).trans (repairEquiv (F.frame v) L S).symm

local notation "Φ" => F.repairObjects L k lin same C fixed aff S v

/-- The actual operation prescribed by a solution of (21.1), in travel order. -/
theorem repairObjects_op (x : Ω) (e : Edge V) :
    (Φ x).op e = (F.op v).base e ≫ (F.op v).act ((value x).val e) := rfl

/-- The inverse object map extracts precisely the ratio in Proposition 21.2. -/
theorem repairObjects_ratio (a : Repair (F.frame v) L S) (e : Edge V) :
    (F.op v).iota ((value ((Φ).symm a)).val e) =
      a.lift e * ((F.op v).lift e)⁻¹ := a.coord_spec e

/-- Strong cancellation recovers every edge value from the repaired
operations alone. This includes the fixed and forbidden edges. -/
theorem repairObjects_unique (a : Repair (F.frame v) L S) (h : (F.op v).C1)
    (ha : (F.op v).adjusted h = a.op) : h = (value ((Φ).symm a)).val :=
  a.coord_unique h ha

/-- Inverting the comparison returns the exact zero test on each edge. -/
theorem repairObjects_eq_base_iff (a : Repair (F.frame v) L S) (e : Edge V) :
    a.op e = (F.op v).base e ↔ (value ((Φ).symm a)).val e = 0 := by
  change _ ↔ a.coord e = 0
  rw [← (F.op v).adjusted_eq_base, a.adjusted_coord]

include same in
/-- The quotient in (21.1) detects existence of actual repairs, even
before passing to isomorphism classes. -/
theorem projection_eq_zero_iff :
    F.projection L k lin S (F.rhs L k C fixed aff v) = 0 ↔
      Nonempty (Repair (F.frame v) L S) := by
  rw [← LinearMap.mem_ker, F.projection_ker]
  constructor
  · rintro ⟨h, e⟩
    exact ⟨Φ (points _ _ _ _ ⟨h, e⟩)⟩
  · rintro ⟨a⟩
    exact ⟨value ((Φ).symm a), equation _⟩

end SHIGURE.Ariadne.InputFamily
