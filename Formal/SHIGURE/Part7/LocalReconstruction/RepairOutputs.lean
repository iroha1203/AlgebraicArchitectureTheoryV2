import Formal.SHIGURE.Part7.LocalReconstruction.RepairRuleComparison
import Formal.SHIGURE.Part6.RepairObservation.Network.Conditional
import Formal.SHIGURE.Part6.RepairObservation.Restore.Values

/-! # Preserving the outputs of Chapter 21 after Theorem 22.5

## Implementation notes

Keep the known information and the responses at every requested probe
as primitive graph slots. No answer on a different input from the same
observation fiber is substituted for the actual edge correction. Use
the original linear problem of Construction 21.1 and its actual action
groupoid. The inverse equivalence on objects reads all coordinates at zero.
Once finite linear charts are fixed, the comparison recovers the numerical
vector at each index, including the free coordinates of a solution.
-/

noncomputable section

namespace SHIGURE.Ariadne.InputFamily

open CategoryTheory Quiver Freeze Space EquationAction Reconstruction Reconstruction.RepairRule
open Reconstruction.RepairRule.Table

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
  {I : Type*} {J : I → Type*} {W : Type*}

local notation "Ω" => F.Solutions L k lin C fixed aff S v
local notation "E₀" => F.correctionProblem L k lin C fixed aff S
local notation "U₀" => edges L (R := F.op 0) k S

/-- Every local comparison reaches the original action groupoid of (21.1). -/
def tableSolutions (c : W ≃ (∀ i, J i)) (w : W) : Table (F.frame v) L S J ≌ Ω :=
  (familyEquivalence c (F.frame v) L S).trans (F.conditional L k lin same C fixed aff S v w)

/-- The comparison of Proposition 21.2 and reconstruction of Theorem 22.5 give precisely
the same physical operations and physical arrows. -/
theorem tableSolutions_physical (c : W ≃ (∀ i, J i)) (w : W) :
    (F.tableSolutions L k lin same C fixed aff S v c w).functor ⋙
      (F.equivalence L k lin same C fixed aff S v).functor =
        toPhysical (F.frame v) L S J := by
  change (toFamily c (F.frame v) L S ⋙
    (F.conditional L k lin same C fixed aff S v w).functor) ⋙ _ = _
  rw [Functor.assoc, F.conditional_toRepairs, toFamily_physical]

/-- The linear correction retains every edge value, independently of the label chart. -/
theorem tableSolutions_value (c : W ≃ (∀ i, J i)) (w : W)
    (a : Table (F.frame v) L S J) (e : Edge V) :
    (value ((F.tableSolutions L k lin same C fixed aff S v c w).functor.obj a)).val e =
      a.ops.apply e 0 := rfl

/-- The linear action retains every translation, including automorphisms with zero effect. -/
theorem tableSolutions_label (c : W ≃ (∀ i, J i)) (w : W)
    {a b : Table (F.frame v) L S J} (f : a ⟶ b) (x : V) :
    (label ((F.tableSolutions L k lin same C fixed aff S v c w).functor.map f)).val x =
      f.graph.apply x 0 := rfl

/-- The whole fiber of the linear equation with the presentation readings separated. -/
def tableCorrections (J : I → Type*) :
    Table (F.frame v) L S J ≃ {h // (E₀).D h = (E₀).rhs v} × Tables J :=
  (solutionEquiv (F.frame v) L S J).trans
    (((F.solutionsEquiv L k lin same C fixed aff S v).symm.trans
      (points _ _ _ _).symm).prodCongr (Equiv.refl _))

include same

/-- No existence assumption is needed on the repair problem or on the input fiber. -/
theorem table_solvable (t : Tables J) :
    (E₀).Solvable v ↔ Nonempty (Table (F.frame v) L S J) :=
  (F.repair_iff L k lin same C fixed aff S v).symm.trans
    ⟨Nonempty.map fun a => (physicalObjects (F.frame v) L S J).symm (a, t.value),
      Nonempty.map (toPhysical (F.frame v) L S J).obj⟩

/-- Boolean validity is exactly nonemptiness of the local fiber at the specified input. -/
theorem table_decision (t : Tables J) (z : Bool) :
    (E₀).Decision v z ↔ (z = true ↔ Nonempty (Table (F.frame v) L S J)) :=
  iff_congr Iff.rfl (F.table_solvable L k lin same C fixed aff S v t)

/-- A failure reply is distinct from a correction whose components are zero. -/
theorem table_none (t : Tables J) :
    (E₀).Valid v none ↔ ¬ Nonempty (Table (F.frame v) L S J) :=
  (F.table_solvable L k lin same C fixed aff S v t).not

/-- The successful numerical reply is exactly the unique accepted graph for its supplied
label and the prescribed correction on all edges. -/
theorem table_some (t : Tables J) (h : U₀) :
    (E₀).Valid v (some h) ↔
      ∃! a : Table (F.frame v) L S J, a.tags = t ∧ ∀ e, a.ops.apply e 0 = h.val e := by
  let e := F.tableCorrections L k lin same C fixed aff S v J
  constructor
  · intro hh
    let x : {h // (E₀).D h = (E₀).rhs v} × Tables J := (⟨h, hh⟩, t)
    refine ⟨e.symm x, ?_, ?_⟩
    · have hx := e.apply_symm_apply x
      exact ⟨congrArg Prod.snd hx,
        fun d => congrArg (fun z => z.1.val.val d) hx⟩
    · intro a ha
      exact e.injective ((Prod.ext (Subtype.ext (Subtype.ext (funext ha.2))) ha.1).trans
        (e.apply_symm_apply x).symm)
  · rintro ⟨a, ha, _⟩
    have he : (e a).1.val = h := Subtype.ext (funext ha.2)
    exact he ▸ (e a).1.property

/-- Known information and any transcript of probes are retained as primitive slots.
For every input this preserves the joint relation, including the failure tag. -/
theorem table_transcript {Y Q : Type*} (known : P → Y) (probe : Q → P → k)
    (asked : Set Q) (s : Y) (answers : Tables (fun _ : Q => k)) (t : Tables J) (z : Option U₀) :
    (known v = s ∧ (∀ i ∈ asked, probe i v = answers.value i) ∧ (E₀).Valid v z) ↔
    ((MapTable.read (fun _ : Unit => known)).graph () v s ∧
      (∀ i ∈ asked, (MapTable.read probe).graph i v (answers.value i)) ∧
      match z with
      | none => ¬ Nonempty (Table (F.frame v) L S J)
      | some h => ∃! a : Table (F.frame v) L S J,
          a.tags = t ∧ ∀ e, a.ops.apply e 0 = h.val e) := by
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  cases z with
  | none => exact F.table_none L k lin same C fixed aff S v t
  | some h => exact F.table_some L k lin same C fixed aff S v t h

/-- The same primitive slots preserve every decision reply. -/
theorem table_decision_transcript {Y Q : Type*} (known : P → Y) (probe : Q → P → k)
    (asked : Set Q) (s : Y) (answers : Tables (fun _ : Q => k)) (t : Tables J) (z : Bool) :
    (known v = s ∧ (∀ i ∈ asked, probe i v = answers.value i) ∧ (E₀).Decision v z) ↔
    ((MapTable.read (fun _ : Unit => known)).graph () v s ∧
      (∀ i ∈ asked, (MapTable.read probe).graph i v (answers.value i)) ∧
      (z = true ↔ Nonempty (Table (F.frame v) L S J))) :=
  and_congr Iff.rfl (and_congr Iff.rfl (F.table_decision L k lin same C fixed aff S v t z))

variable {l d g : ℕ}
  (a : P ≃ₗ[k] (Fin l → k))
  (b : (edges L (R := F.op 0) k S) ≃ₗ[k] (Fin d → k))
  (c : (G2 k L.P (F.op 0)) ≃ₗ[k] (Fin g → k))

local notation "M" => Correction.inCoordinates (E₀) a b c

/-- Every evaluated correction in the selected finite chart corresponds to a unique
strict local table. Empty solution fibers are included. -/
def coordinateTables :
    {x : Fin d → k // (M).D x = (M).rhs (a v)} ≃ Strict (F.frame v) L S :=
  (F.coordinateRepairs L k lin same C fixed aff S a b c v).trans
    (strictObjects (F.frame v) L S).symm

/-- Each numerical component agrees with the specified chart, without selecting a class
representative or discarding any free coordinates. -/
theorem coordinateTables_value (x : {x : Fin d → k // (M).D x = (M).rhs (a v)}) (i : Fin d) :
    b (F.coordinateTables L k lin same C fixed aff S v a b c x).valid.solution.h i =
      x.val i := by
  let T := F.coordinateTables L k lin same C fixed aff S v a b c x
  have h : strictObjects (F.frame v) L S T =
      F.coordinateRepairs L k lin same C fixed aff S a b c v x :=
    (strictObjects (F.frame v) L S).apply_symm_apply _
  have hv : T.valid.solution.h = (b.symm x.val : U₀) := by
    apply Subtype.ext
    have hc := F.coordinateRepairs_coord L k lin same C fixed aff S a b c v x
    rw [← h] at hc
    exact (congrArg (fun y : Solution (F.frame v) L S => y.h.val)
      T.valid.solution.solve_realize).symm.trans hc
  exact congrFun ((congrArg b hv).trans (b.apply_symm_apply x.val)) i

/-- In fixed coordinates the exceptional tag is valid exactly on an empty local fiber. -/
theorem coordinateTables_none (t : Tables J) :
    (M).Valid (a v) none ↔ ¬ Nonempty (Table (F.frame v) L S J) :=
  ((E₀).valid_inCoordinates_iff a b c v none).trans (F.table_none L k lin same C fixed aff S v t)

/-- The fixed coordinate values, including zeros, recover exactly the corresponding
correction on every original edge. -/
theorem coordinateTables_some (t : Tables J) (x : Fin d → k) :
    (M).Valid (a v) (some x) ↔ ∃! A : Table (F.frame v) L S J,
      A.tags = t ∧ ∀ e, A.ops.apply e 0 = (b.symm x).val e :=
  ((E₀).valid_inCoordinates_iff a b c v (some x)).trans
    (F.table_some L k lin same C fixed aff S v t (b.symm x))

end SHIGURE.Ariadne.InputFamily
