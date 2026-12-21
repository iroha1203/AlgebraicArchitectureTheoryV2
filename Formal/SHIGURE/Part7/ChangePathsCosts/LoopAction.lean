import Formal.SHIGURE.Part4.Ariadne.ActionLawObjects
import Formal.SHIGURE.Part4.Ariadne.AffineLawFrame
import Formal.SHIGURE.Part4.Ariadne.ClassifyObstruction
import Formal.SHIGURE.Part7.ChangePathsCosts.AdmissiblePathsCosts

/-! # A loop with an admissible identity and a stationary path (Example E.2)

## Implementation notes

The single loop is a named generator of the quiver of §11.1. Empty index
types remove all face equations and higher comparisons. An empty fixed part
leaves both the vertex and the loop free. Fixing the vertex would suppress
the degree-zero group in this calculation.

We use the actual affine tower of §11 with the identity as reference. Its
kernel coordinates identify each carrier with the additive group of the
field. The primitive Law is tested on arbitrary functions in these coordinates
before deriving the translation formula. The repair criterion gives
the specified obstruction for this same frame. The stationary path of §8.4
uses the accepted active model itself as both endpoints.
-/

universe u

noncomputable section

namespace SHIGURE.LoopCohomology

open CategoryTheory SHIGURE.Ariadne SHIGURE.AdmissiblePathsCosts SHIGURE.SemanticChanges
open SHIGURE.Ariadne.AffineTower

/-- The single vertex of Example E.2, with one generator of type `Unit`. -/
abbrev Vertex := Quiver.SingleObj Unit

/-- The unique named loop of Example E.2. -/
abbrev loop : Edge Vertex := ⟨default, default, ()⟩

/-- The only relation data of Example E.2 are the empty families of faces and scripts. -/
def cells : Cells.{0,0,0,0} Vertex where
  F := Empty
  src f := f.elim
  tgt f := f.elim
  left f := f.elim
  right f := f.elim
  G := Empty
  start g := g.elim
  finish g := g.elim
  initial g := g.elim
  final g := g.elim
  upper g := g.elim
  lower g := g.elim

/-- In Example E.2 the action Law is the only restriction on the loop. -/
def layout : Layout cells where
  P := {
    vertices := ∅
    edges := ∅
    faces := ∅
    triples := ∅
    edge _ h := h.elim
    face _ h := h.elim
    triple _ h := h.elim }
  candidates := ∅
  outside _ h := h.elim

variable (k : Type u) [Field k]

/-- Both the original and reference loop of Example E.2 use the identity affine map.
The affine tower takes a family indexed by edges. There is just one such edge
(`eq_loop`), so this family is intentionally constant. -/
def reference : Edge Vertex → (k ≃ᵃ[k] k) := Function.const (Edge Vertex) 1

/-- The coefficient system of Example E.2 in the affine tower of Theorem 11.13. -/
abbrev system := selection (reference k) (reference k)

/-- The frame of Example E.2 has no face comparisons to supply. -/
def diagram : Frame cells (system k) :=
  frame (reference k) (reference k) cells (fun f => Empty.elim f) (fun f => Empty.elim f)

/-- Coordinates of an arbitrary proposed operation of Example E.2 in the regular model. -/
def operation (f : k → k) : ActiveOps (system k).A :=
  fun e b => (label (reference k) (reference k) e.2.1).symm
    (f (label (reference k) (reference k) e.1 b))

/-- Positive and negative tests of the action Law of Example E.2, valid over every field. -/
theorem identity_and_constant :
    (∀ a x : k, id (a + x) = a + id x) ∧
    ¬ ∀ a x : k, (fun _ : k => (0 : k)) (a + x) = a + (fun _ : k => (0 : k)) x := by
  refine ⟨fun _ _ => rfl, fun h => (show (0 : k) ≠ 1 from zero_ne_one) ?_⟩
  exact (h 1 0).trans (add_zero 1)

/-- In Example E.2 the primitive Law alone forces a translation on the field. -/
theorem commutes_iff_translation (f : k → k) :
    (∀ a x : k, f (a + x) = a + f x) ↔ ∃ b : k, f = ⇑(shift k b) := by
  constructor
  · intro h
    refine ⟨f 0, ?_⟩
    funext x
    rw [shift_apply, add_comm]
    simpa only [add_zero] using h x 0
  · rintro ⟨b, rfl⟩ a x
    exact add_left_comm b a x

/-- Exhaust the named generators before computing the groups of Example E.2. -/
theorem eq_loop (e : Edge Vertex) : e = loop := by
  rcases e with ⟨x, y, a⟩
  change Unit at a
  cases x
  cases y
  cases a
  rfl

/-- This is a finite presentation in the sense of Setting 11.1. -/
theorem finite_cells : cells.IsFinite where
  vertices := Finite.of_surjective (fun _ : Unit => (default : Vertex))
    (fun x => ⟨(), Subsingleton.elim _ _⟩)
  edges := Finite.of_surjective (fun _ : Unit => loop) (fun e => ⟨(), (eq_loop e).symm⟩)
  faces := by change Finite Empty; infer_instance
  triples := by change Finite Empty; infer_instance

/-- The actual transport of §11 on the unique edge of Example E.2 is the identity. -/
theorem transport (b : (system k).A default) : (system k).edgeRho loop b = b := by
  apply (label (reference k) (reference k) default).injective
  exact edge (reference k) (reference k) loop b

/-- On the unique edge, reading a proposed operation in the field recovers every value. -/
theorem operation_apply (f : k → k) (b : (system k).A default) :
    label (reference k) (reference k) default (operation k f loop b) =
      f (label (reference k) (reference k) default b) :=
  (label (reference k) (reference k) default).apply_symm_apply _

/-- The actual primitive conditions of §11 accept the identity of Example E.2. -/
theorem identity_allowed : ActionData.Allowed (diagram k) layout ∅ (operation k id) := by
  refine ⟨?_, fun f => Empty.elim f, fun _ h => h.elim, fun e => False.elim e.property⟩
  intro e g b
  obtain rfl := eq_loop e
  change (system k).A default at b
  change operation k id loop (g + b) = (system k).edgeRho loop g + operation k id loop b
  rw [transport]
  apply (label (reference k) (reference k) default).injective
  rw [operation_apply, map_add, map_add, operation_apply]
  rfl

/-- The same §11 tests reject a constant operation despite the absence of faces. -/
theorem constant_rejected :
    ¬ ActionData.Allowed (diagram k) layout ∅ (operation k (fun _ => 0)) := by
  intro h
  let g := (label (reference k) (reference k) default).symm 1
  have hg := h.equivariant loop g (0 : (system k).A default)
  change operation k (fun _ => 0) loop (g + 0) =
    (system k).edgeRho loop g + operation k (fun _ => 0) loop 0 at hg
  rw [transport] at hg
  have bad := congrArg (label (reference k) (reference k) default) hg
  rw [operation_apply, map_add, operation_apply, add_zero] at bad
  exact zero_ne_one (bad.trans ((label (reference k) (reference k) default).apply_symm_apply 1))

/-- The §11 regular action tests impose exactly the stated Law on an arbitrary function in E.2. -/
theorem allowed_iff_commutes (f : k → k) :
    ActionData.Allowed (diagram k) layout ∅ (operation k f) ↔
      ∀ a x : k, f (a + x) = a + f x := by
  constructor
  · intro h a x
    let l := label (reference k) (reference k) default
    have eq := h.equivariant loop (l.symm a) (l.symm x)
    change operation k f loop (l.symm a + l.symm x) =
      (system k).edgeRho loop (l.symm a) + operation k f loop (l.symm x) at eq
    rw [transport] at eq
    have read := congrArg (label (reference k) (reference k) default) eq
    rw [operation_apply, map_add, map_add, operation_apply] at read
    simpa only [l, AddEquiv.apply_symm_apply] using read
  · intro h
    refine ⟨?_, fun g => Empty.elim g, fun _ he => he.elim, fun e => False.elim e.property⟩
    intro e g b
    obtain rfl := eq_loop e
    change (system k).A default at b
    change operation k f loop (g + b) = (system k).edgeRho loop g + operation k f loop b
    rw [transport]
    apply (label (reference k) (reference k) default).injective
    rw [operation_apply, map_add, map_add, operation_apply]
    exact h _ _

/-- Every translation, and only a translation, can serve as the loop of Example E.2. -/
theorem allowed_iff_translation (f : k → k) :
    ActionData.Allowed (diagram k) layout ∅ (operation k f) ↔ ∃ b : k, f = ⇑(shift k b) :=
  (allowed_iff_commutes k f).trans (commutes_iff_translation k f)

/-- The active model accepted in Example E.2 acts by the identity at every input. -/
theorem identity_operation (b : (system k).A default) :
    (identity_allowed k).target.op loop b = b :=
  (label (reference k) (reference k) default).injective (operation_apply k id b)

/-- The actual repair obtained from the accepted identity leaves the original loop unchanged. -/
theorem repair_operation :
    (identity_allowed k).solution.realize.op loop = (system k).original loop := by
  have hz : (identity_allowed k).solution.h.val loop = 0 := identity_operation k 0
  exact (((system k).adjusted_eq_base (identity_allowed k).solution.h.val loop).mpr hz).trans
    (AffineTower.base (reference k) (reference k) loop)

/-- The coherence test of §11 has no triple in the diagram of Example E.2. -/
theorem coherent : (diagram k).Coherent := fun g => Empty.elim g

/-- The empty fixed part of Example E.2 contributes no face test. -/
theorem fixed_faces : layout.P.Fixed (diagram k) := fun f => Empty.elim f

/-- The actual §11 existence criterion for the particular frame of Example E.2. -/
theorem repair_iff :
    Nonempty (Repair (diagram k) layout ∅) ↔
      layout.obstruction ∅ (diagram k) (fixed_faces k) (coherent k) = 0 :=
  layout.repair_iff (diagram k) ∅ (fixed_faces k) (coherent k)

/-- The accepted identity itself supplies a repair and hence kills the specified class of §11. -/
theorem obstruction_zero :
    layout.obstruction ∅ (diagram k) (fixed_faces k) (coherent k) = 0 :=
  (repair_iff k).mp ⟨(identity_allowed k).solution.realize⟩

/-- Example E.2 has a stationary path on the actual accepted active model of §11. -/
theorem stationary_exists :
    ∃ x : Between (𝟭 (ChangeGroupoid (Active (diagram k))))
        (identity_allowed k).target (identity_allowed k).target 0,
      (x.fst.vertex 0).of = (identity_allowed k).target ∧
      ∀ c, pathCost c x.fst = 0 :=
  ⟨stationary _ _, rfl, fun c => pathCost_zero c _⟩

end SHIGURE.LoopCohomology
