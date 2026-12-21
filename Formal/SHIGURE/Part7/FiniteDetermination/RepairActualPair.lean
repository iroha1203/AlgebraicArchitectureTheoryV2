import Formal.SHIGURE.Part7.FiniteDetermination.RepairNative
import Formal.SHIGURE.Part6.RepairObservation.Network.Defect
import Formal.SHIGURE.Part6.RepairObservation.Network.Examples

/-! # Two valid inputs on one fixed edge (Theorem 23.2)

## Implementation notes

Use the actual affine tower from (21.2). The earlier example fixes the
first face, so its failing input never enters the repair problem. Fix
only the vertices and edges here. Both inputs then pass the test on
three-cells. The edge cannot move, so the first discrepancy survives.
Both results below use exactly the same four matrices and the same
coordinate maps on the native cochains. We first check existence via
Theorem 11.5, independently of the algorithm under test.
-/

noncomputable section
namespace SHIGURE.Ariadne.Network.Tests

open Quiver Matrix Freeze Space AffineTower
section NativePair

open CategoryTheory

universe a u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  {P : Type a} (F : InputFamily P K p q X) (L : Layout K)
  [AddCommGroup P] [Module ℚ P]
  [∀ x, Module ℚ ((F.op 0).A x)]
  (lin : ∀ (e : Edge V) (r : ℚ) (b : (F.op 0).A e.1),
    (F.op 0).edgeRho e (r • b) = r • (F.op 0).edgeRho e b)
  (same : ∀ (v : P) (e : Edge V) (b : (F.op 0).A e.1),
    (F.op v).edgeRho e b = (F.op 0).edgeRho e b)
  (C : P →ₗ[ℚ] (F.op 0).C2 K)
  (fixed : ∀ v, L.P.Fixed (F.frame v))
  (aff : ∀ v, (F.frame v).delta = (F.frame 0).delta + C v)
  (S : Set L.Candidate) (v : P)

/-- With every edge fixed, the uncorrected comparison must already hold.
Use the original signed equation of Theorem 11.5 before choosing any coordinates. -/
private theorem fixed_criterion {R : Selection p q X} (H : Frame K R)
    (all : ∀ e, e ∈ L.P.edges) : Nonempty (Repair H L S) ↔ H.delta = 0 := by
  constructor
  · rintro ⟨B⟩
    have hz : B.solve.h.val = 0 := by
      funext e
      exact congrFun (show L.P.cut1 R B.solve.h.val = 0 from
        B.solve.h.property.1) ⟨e, all e⟩
    have h := B.solve.equation
    rw [hz, map_zero, eq_comm, neg_eq_zero] at h
    exact h
  · intro h
    have e : R.d1 K 0 = -H.delta := by rw [h, map_zero, neg_zero]
    exact ⟨(show Solution H L S from ⟨0, e⟩).realize⟩

/-- Pick finite coordinates only after the correction and face spaces are fixed. -/
private def chart (X : Type*) [AddCommGroup X] [Module ℚ X] [FiniteDimensional ℚ X] :
    X ≃ₗ[ℚ] (Fin (Module.finrank ℚ X) → ℚ) :=
  (Module.finBasis ℚ X).equivFun

/-- A single system computed from the given coordinates returns a table and
a separating row on the two specified inputs. -/
private def ComputedPair : Prop :=
    ∃ (nv nf ne nh ny : ℕ) (a : (F.op 0).C0 ≃ₗ[ℚ] (Fin nv → ℚ))
      (c : L.P.C0 (F.op 0) ≃ₗ[ℚ] (Fin nf → ℚ))
      (z : (F.op 0).C1 ≃ₗ[ℚ] (Fin ne → ℚ)) (b : edges L (R := F.op 0) ℚ S ≃ₗ[ℚ] (Fin nh → ℚ))
      (y : G2 ℚ L.P (F.op 0) ≃ₗ[ℚ] (Fin ny → ℚ)),
      let M := F.repairSystem L ℚ lin S a c z b y
      let r := fun w => y (F.rhs L ℚ C fixed aff w)
      (∃ x, M.run (r 0) = .inl (M.table x) ∧ M.D *ᵥ x = r 0) ∧
      ∃ ψ, M.run (r v) = .inr ψ ∧ ψ ᵥ* M.D = 0 ∧ ψ ⬝ᵥ r v ≠ 0

include same in
/-- Choose coordinates once for the entire family and use both output theorems. -/
private theorem compute_pair (fin : K.IsFinite)
    [∀ x, FiniteDimensional ℚ ((F.op 0).A x)]
    (h : Nonempty (Repair (F.frame 0) L S)) (g : ¬ Nonempty (Repair (F.frame v) L S)) :
    ComputedPair F L lin C fixed aff S v := by
  classical
  letI := fin.vertices
  letI := fin.edges
  letI := fin.faces
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite (Edge V)
  letI := Fintype.ofFinite L.P.vertices
  letI := Fintype.ofFinite K.F
  let a := chart (F.op 0).C0
  let c := chart (L.P.C0 (F.op 0))
  let z := chart (F.op 0).C1
  let b := chart (edges L (R := F.op 0) ℚ S)
  let y := chart (G2 ℚ L.P (F.op 0))
  refine ⟨_, _, _, _, _, a, c, z, b, y, ?_, ?_⟩
  · exact (F.repair_matrix_success L ℚ lin same C fixed aff S 0 a c z b y).mp h
  · obtain ⟨ψ, hz, hd, hr, _⟩ :=
      (F.repair_matrix_failure L ℚ lin same C fixed aff S v a c z b y).mp g
    exact ⟨ψ, hz, hd, hr⟩

end NativePair

section Comparisons

variable {V W P : Type} [Quiver.{0} V] {K : Cells.{0,0,0,0} V}
  [AddCommGroup P] [Module ℚ P] [AddCommGroup W] [Module ℚ W]
  (D : Primitives ℚ P W K) (L : Layout K)
  (align : ∀ f, linearPart D.M (K.left f) = linearPart D.M (K.right f))

/-- When no edge can move, the original primitive comparisons suffice. -/
private theorem repair_criterion (all : ∀ e, e ∈ L.P.edges) (v : D.input L.P) :
    Nonempty (Repair ((D.family (D.ref 0) L.P align).frame v) L ∅) ↔ D.delta v.val = 0 := by
  refine (fixed_criterion L ∅ _ all).trans ?_
  rw [funext_iff, funext_iff]
  refine forall_congr' fun f => ?_
  rw [← D.delta_label (D.ref 0) L.P align v f]
  exact (map_eq_zero_iff _ (label (D.ref 0) (D.ref 0) (K.tgt f)).injective).symm

end Comparisons

attribute [local instance] quiver

local notation "D" => (data ℚ)
local notation "L" => Primitives.ref (data ℚ) 0

/-- The whole one-skeleton is fixed. No face condition is imposed on the input. -/
private def skeleton : Closed cells where
  vertices := Set.univ
  edges := Set.univ
  faces := ∅
  triples := ∅
  edge _ _ := ⟨trivial, trivial⟩
  face _ h := False.elim h
  triple _ h := False.elim h

/-- No candidate can be added to this fixed loop. -/
private def scope : Layout cells := ⟨skeleton, ∅, fun _ h => False.elim h⟩

/-- The comparison at the origin obeys the fixed conditions. -/
private theorem fixed_zero : ∀ f ∈ scope.P.faces, (D).delta 0 f = 0 :=
  fun _ h => False.elim h

/-- The initial three-cell script agrees. -/
private theorem pasted_zero : tripleMap (D).M cells (D).c₀ = 0 := map_zero _

/-- The nonzero input passes both input tests, including the actual script. -/
private def alternate : (D).input scope.P :=
  ⟨(0, 1, 0), ((D).mem_input_iff scope.P fixed_zero pasted_zero _).mpr
    ⟨fun _ h => False.elim h, funext fun _ => pasted_value ℚ _⟩⟩

local notation "𝓕" => Primitives.family (data ℚ) L (Layout.P scope) (aligned ℚ)
local notation "hρ" => Primitives.lin (data ℚ) L (Layout.P scope) (aligned ℚ)
local notation "hσ" => Primitives.same (data ℚ) L (Layout.P scope) (aligned ℚ)
local notation "C" => Primitives.coefficient (data ℚ) L (Layout.P scope)
local notation "h₀" =>
  Primitives.family_fixed (data ℚ) L (Layout.P scope) (aligned ℚ) fixed_zero pasted_zero
local notation "hδ" => Primitives.affine (data ℚ) L (Layout.P scope) (aligned ℚ)

/-- Both inputs belong to the same original input family, with opposite outcomes. -/
private theorem repairs :
    Nonempty (Repair ((𝓕).frame 0) scope ∅) ∧
      ¬ Nonempty (Repair ((𝓕).frame alternate) scope ∅) := by
  have h := repair_criterion D scope (aligned ℚ) (fun _ => trivial)
  refine ⟨(h 0).mpr ?_, mt (h alternate).mp ?_⟩
  · change (D).delta 0 = 0
    rw [(D).delta_zero]
    change 0 + faceMap (D).M cells 0 = 0
    rw [map_zero, add_zero]
  · intro e
    exact one_ne_zero ((fixed_value ℚ alternate.val).symm.trans (congrFun e false))

/-- All four sets of generators are finite even though the loop has arbitrarily long paths. -/
private theorem finite_cells : cells.IsFinite where
  vertices := inferInstance
  edges := by
    change Finite (Σ _ : Unit, Σ _ : Unit, Unit)
    infer_instance
  faces := inferInstanceAs (Finite Bool)
  triples := inferInstanceAs (Finite Unit)

/-- On this single input family, actual repairs exist at zero and fail at
the admissible input (0,1,0). The same matrix system returns a solution
table in the former case and a separating row in the latter. -/
theorem repair_matrix_actual_pair :
    alternate.val = (0, 1, 0) ∧
    Nonempty (Repair ((𝓕).frame 0) scope ∅) ∧
    ¬ Nonempty (Repair ((𝓕).frame alternate) scope ∅) ∧
    ComputedPair 𝓕 scope hρ C h₀ hδ ∅ alternate := by
  letI : ∀ x, FiniteDimensional ℚ (((𝓕).op 0).A x) :=
    fun x => AffineTower.finite L L x
  exact ⟨rfl, repairs.1, repairs.2, compute_pair 𝓕 scope hρ hσ C h₀ hδ ∅ alternate
    finite_cells repairs.1 repairs.2⟩

/-- Repeating the first input in the same family cannot give both branches,
regardless of the choice of coordinates. -/
theorem computed_pair_zero_false :
    ¬ ComputedPair 𝓕 scope hρ C h₀ hδ ∅ 0 := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, hp, _⟩, _, hn, _⟩
  cases hp.symm.trans hn

end SHIGURE.Ariadne.Network.Tests
