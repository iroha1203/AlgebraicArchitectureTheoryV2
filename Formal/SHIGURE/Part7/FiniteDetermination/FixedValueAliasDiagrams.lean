import Formal.SHIGURE.Part7.FiniteDetermination.FixedValueAliases
import Formal.SHIGURE.Part7.FiniteDetermination.FixedValueDiagrams
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationAliasDiagrams

/-! # Fixed values on renamed diagram completions (Theorem 23.2)

## Implementation notes

The two presentations in Definition 8.11 have independent carriers.
A native ambient functor agrees with its vertex data by the given readback
equation. Use that equation to read its state actions on the chosen codes
without assuming it is the lift of a previously accepted table.
The finite checks on generators determine the condition on all quotient
arrows. Requiring equality only along the fixed subdiagram could lose
observations at vertices outside its image.
-/

universe u v w r s t z k l b c m n o

namespace SHIGURE.FiniteDetermination.Search.Alias.Carriers

open CategoryTheory Observation Labeling Presentation

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}
variable {P : Type r} [Groupoid.{s} P] {V : Type t} [Quiver.{z} V]
variable {W : Type k} [Quiver.{l} W]
variable {D : Diagram L P V} {R : HomRel (Paths V)} {K : HomRel (Paths W)}
variable {ι : Shape K ⥤ Shape R} {F : D.Fixed ι}
variable (e d : Carriers L) (v : ValueNames.{u,v,w,o} L)

/-- The readback equation of a native functor identifies its state space
at each vertex with the inventory specified in Theorem 23.2. -/
noncomputable def vertexStates (p : (e.diagrams D).Native R) (a : V) :
    Total.States (p.2.val.obj (vertex R a)) ≃ (e.labels.input ((D.index a).obj p.1.tag)).Tagged :=
  Equiv.cast (congrArg (fun X : V ⥤q TotalModel.{u} => Total.States (X.obj a)) p.2.property)

/-- The forward alias already uses the chosen vertex states on the nose. -/
theorem vertex_states_apply (x : D.Solution R) (a : V) (p) :
    e.vertexStates (e.ambient D R x) a p = p := rfl

/-- Read an arbitrary quotient arrow of the actual renamed functor at
its two listed vertices, without enumerating morphisms of the shape. -/
noncomputable def diagramAction (p : (e.diagrams D).Native R) {a b : V}
    (f : vertex R a ⟶ vertex R b) :
    (e.labels.input ((D.index a).obj p.1.tag)).Tagged →
      (e.labels.input ((D.index b).obj p.1.tag)).Tagged :=
  e.vertexStates p b ∘ Total.action (p.2.val.map f) ∘ (e.vertexStates p a).symm

/-- Naturality of the vertex bijections gives the action on every ambient
morphism, including noninvertible paths of arbitrary length. -/
theorem diagram_action (x : D.Solution R) {a b : V} (f : vertex R a ⟶ vertex R b) :
    e.diagramAction (e.ambient D R x) f =
      Total.action ((e.iso (x.node a)).homCongr (e.iso (x.node b)) (x.diagram.map f)) := by
  change Total.action ((e.ambient D R x).2.val.map f) = _
  have h : x.diagram.map f ≫ (e.iso (x.node b)).hom =
      (e.iso (x.node a)).hom ≫ (e.ambient D R x).2.val.map f :=
    (e.ambientIso x).hom.naturality f
  rw [Iso.homCongr_apply, h, Iso.inv_hom_id_assoc]

/-- Each actual ambient arrow has the same fixed-value test in both displays. -/
theorem ambient_test (x : D.Solution R) {a b : V} (f : vertex R a ⟶ vertex R b) :
    (e.valueNames v).test (x.node a).index (x.node b).index (e.diagramAction (e.ambient D R x) f) =
      v.test (x.node a).index (x.node b).index (Total.action (x.diagram.map f)) := by
  rw [diagram_action, test_hom_congr]

/-- All arrows of the independent fixed shape obey the corresponding formula. -/
theorem fixed_test (F : D.Fixed ι) {a b : W} (f : vertex K a ⟶ vertex K b) :
    (d.valueNames v).test (F.values.node a).index (F.values.node b).index
      (Total.action ((d.fixedDiagram F).map f)) =
    v.test (F.values.node a).index (F.values.node b).index (Total.action (F.diagram.map f)) :=
  d.test_hom_congr v (x := F.values.node a) (y := F.values.node b) (F.diagram.map f)

/-- Test both actions of a given natural identification on the new codes.
The readback at the image vertex handles the arbitrary shape map of §23.1. -/
noncomputable def fixedCheck (p : e.Completion d F) (a : W) : Bool :=
  let b := atVertex ι a
  let i := (D.index b).obj p.1.1.tag
  let j := (F.values.node a).index
  let g := p.2.2.val.app (vertex K a)
  e.testTo d v i j (Total.action g.hom ∘ (e.vertexStates p.1 b).symm) &&
    d.testTo e v j i (e.vertexStates p.1 b ∘ Total.action g.inv)

/-- Independent renamings of the two diagrams preserve and reflect the
two fixed-identification checks at every vertex, including isolated ones. -/
theorem fixed_check_eq (x : F.Solution) (a : W) :
    e.fixedCheck d v (e.completionEquiv d F x) a = v.check (x.raw.ident a) := by
  let b := atVertex ι a
  let p := e.completionEquiv d F x
  let u := x.raw.ambient.node b
  let w := F.values.node a
  let g : (e.node u).obj ≅ (d.node w).obj := p.2.2.val.app (vertex K a)
  have h : g = (e.iso u).isoCongr (d.iso w) (Node.realize (x.raw.ident a)) := Iso.ext rfl
  have eq : e.fixedCheck d v p a = e.checkIso d v u w g := rfl
  rw [eq, h, check_iso_congr]

/-- The native fixed-value check on the two finite generator lists and
all components of the independently renamed fixed identification. -/
noncomputable def completionTest (G : Generators V) (p : e.Completion d F) : Bool :=
  (G.edges.values.all fun j => (e.valueNames v).test ((D.index j.1).obj p.1.1.tag)
    ((D.index j.2.1).obj p.1.1.tag) (e.diagramAction p.1 (edge R j.2.2))) &&
  ((F.graph.edges.values.all fun j => (d.valueNames v).test (F.values.node j.1).index
    (F.values.node j.2.1).index (Total.action ((d.fixedDiagram F).map (edge K j.2.2)))) &&
    F.graph.vertices.values.all (e.fixedCheck d v p))

/-- The finite test of Theorem 23.2 before and after renaming has exactly
the same result, including on a completion failing one or more checks. -/
theorem completion_test_eq (G : Generators V) (x : F.Solution) :
    e.completionTest d v G (e.completionEquiv d F x) = v.diagramTest G x := by
  refine congrArg₂ Bool.and (congrArg (List.all G.edges.values) (funext fun j => ?_))
    (congrArg₂ Bool.and (congrArg (List.all F.graph.edges.values) (funext fun j => ?_))
      (congrArg (List.all F.graph.vertices.values) (funext (e.fixed_check_eq d v x))))
  · have h := e.ambient_test v x.raw.ambient (edge R j.2.2)
    rw [x.raw.ambient.edge_action j] at h
    exact h
  · have h := d.fixed_test v F (edge K j.2.2)
    rw [F.edge_action j] at h
    exact h

/-- Inverse transport recovers the requirement on the original table
for every native completion and every chosen natural identification. -/
theorem completion_test_iff (G : Generators V) (p : e.Completion d F) :
    e.completionTest d v G p = true ↔ v.DiagramValid ((e.completionEquiv d F).symm p) := by
  obtain ⟨x,rfl⟩ := (e.completionEquiv d F).surjective p
  rw [completion_test_eq, v.diagram_test_iff, Equiv.symm_apply_apply]

/-- Theorem 23.2 for arbitrary native functors in the new coordinates.
The finite test is equivalent to preservation on *all* morphisms of
both quotient categories, together with the two identification tests. -/
theorem completion_values_iff (G : Generators V) (p : e.Completion d F) :
    e.completionTest d v G p = true ↔
      (∀ (a b : V) (f : vertex R a ⟶ vertex R b),
        (e.valueNames v).Keeps ((D.index a).obj p.1.1.tag) ((D.index b).obj p.1.1.tag)
          (e.diagramAction p.1 f)) ∧
      (∀ (a b : W) (f : vertex K a ⟶ vertex K b),
        (d.valueNames v).Keeps (F.values.node a).index (F.values.node b).index
          (Total.action ((d.fixedDiagram F).map f))) ∧
      ∀ a : W, e.fixedCheck d v p a = true := by
  obtain ⟨x,rfl⟩ := (e.completionEquiv d F).surjective p
  rw [completion_test_eq, v.diagram_test_iff, v.diagram_valid_iff]
  refine and_congr (forall_congr' fun a => forall_congr' fun b => forall_congr' fun f => ?_)
    (and_congr (forall_congr' fun a => forall_congr' fun b => forall_congr' fun f => ?_)
      (forall_congr' fun a => ?_))
  · rw [← v.test_iff, ← (e.valueNames v).test_iff, ← e.ambient_test v x.raw.ambient f]
    rfl
  · rw [← v.test_iff, ← (d.valueNames v).test_iff, d.fixed_test]
  · rw [fixed_check_eq, v.check_iff]
    rfl

variable {x y : F.Solution}

/-- Test the actual natural comparison in the renamed two-fiber on the
forward and inverse actions at every ambient vertex of Definition 8.11. -/
noncomputable def completionCheck (G : Generators V) (p : e.CompletionSquare d x y) : Bool :=
  G.vertices.values.all fun a =>
    e.checkIso e v (x.raw.ambient.node a) (y.raw.ambient.node a)
      (p.2.val.fst.iso.app (vertex R a))

/-- Every vertex of the full comparison, including those outside the fixed
shape, has exactly the two tests of its original table. -/
theorem completion_component_check (f : x ⟶ y) (a : V) :
    e.checkIso e v (x.raw.ambient.node a) (y.raw.ambient.node a)
      ((e.completionSquares d x y f).2.val.fst.iso.app (vertex R a)) = v.check (f.val.val.2 a) := by
  have h : (e.completionSquares d x y f).2.val.fst.iso.app (vertex R a) =
      (e.iso (x.raw.ambient.node a)).isoCongr (e.iso (y.raw.ambient.node a))
        (Node.realize (f.val.val.2 a)) := Iso.ext rfl
  rw [h, check_iso_congr]

/-- The Boolean result on an arbitrary computed comparison is preserved. -/
theorem completion_check_eq (G : Generators V) (f : x ⟶ y) :
    e.completionCheck d v G (e.completionSquares d x y f) = v.diagramCheck G f :=
  congrArg (List.all G.vertices.values) (funext (e.completion_component_check d v f))

/-- All natural comparisons in the new names are covered by the two-way
test on their preimages in the finite groupoid of Theorem 23.2. -/
theorem completion_check_iff (G : Generators V) (p : e.CompletionSquare d x y) :
    e.completionCheck d v G p = true ↔
      v.DiagramPreserves ((e.completionSquares d x y).symm p) := by
  obtain ⟨f,rfl⟩ := (e.completionSquares d x y).surjective p
  rw [completion_check_eq, v.diagram_check_iff, Equiv.symm_apply_apply]

/-- Each direction of the actual identification must read the same fixed
name at the independently coded endpoints, with the ambient readback used
in the appropriate direction. -/
theorem fixed_check_iff (p : e.Completion d F) (a : W) :
    let b := atVertex ι a
    let i := (D.index b).obj p.1.1.tag
    let j := (F.values.node a).index
    let g := p.2.2.val.app (vertex K a)
    e.fixedCheck d v p a = true ↔
      (∀ x c, (e.valueNames v).name i x = some c →
        (d.valueNames v).name j (Total.action g.hom ((e.vertexStates p.1 b).symm x)) = some c) ∧
      (∀ y c, (d.valueNames v).name j y = some c →
        (e.valueNames v).name i (e.vertexStates p.1 b (Total.action g.inv y)) = some c) := by
  dsimp only
  rw [fixedCheck, Bool.and_eq_true, test_to_iff, test_to_iff]
  rfl

/-- The test on a renamed square includes precisely the two fixed-value
conditions at every vertex of its actual natural comparison. -/
theorem completion_check_vertices_iff (G : Generators V) (p : e.CompletionSquare d x y) :
    e.completionCheck d v G p = true ↔
      ∀ a : V, e.checkIso e v (x.raw.ambient.node a) (y.raw.ambient.node a)
        (p.2.val.fst.iso.app (vertex R a)) = true :=
  all_iff _ _

section Records

variable {Q : Type b} {Q' : Type c} {U : Q → Type m} {U' : Q' → Type n}
variable {O : ObjectTests (F.Solution × Choice U)}
variable {C : ∀ x y : F.Solution × Choice U, ComparisonTests ((x.1 ⟶ y.1) × (x.2 ⟶ y.2))}
variable (h : v.DiagramLaws O C) (q : Q ≃ Q') (names : ∀ a, U a ≃ U' (q a))
variable (t : D.Tests R)

/-- Pulling the original tests back to arbitrary native coordinates imposes
the actual identities on the renamed diagrams, with the original choice
and evaluation read independently by the given procedures. -/
theorem completion_record_iff (p : e.Completion d F × Choice U') :
    let x := ((e.completionEquiv d F).symm p.1,(choicesEquiv (W := U) q).symm p.2)
    (v.diagramRestrictions t.graph O C h).objects.valid x ↔
      O.valid x ∧ e.completionTest d v t.graph p.1 = true :=
  (v.diagram_objects_iff t.graph O _).trans
    (and_congr_right fun _ => (e.completion_test_iff d v t.graph p.1).symm)

variable (i j : (v.diagramRestrictions t.graph O C h).Record)

/-- The independently supplied correspondence of the selected witnesses
enters the original comparison procedure while the whole natural square
is tested for the Chapter 7 identities in its given coordinates. -/
theorem completion_comparison_iff (p : e.CompletionSquare d i.data.1 j.data.1 ×
    (choicesEquiv (W' := U') q i.data.2 ⟶ choicesEquiv q j.data.2)) :
    let f := ((e.completionSquares d i.data.1 j.data.1).symm p.1,
      (witnessEquiv q names i.data.2 j.data.2).symm p.2)
    ((v.diagramRestrictions t.graph O C h).compare i.data j.data).valid f ↔
      (C i.data j.data).valid f ∧ e.completionCheck d v t.graph p.1 = true :=
  (v.diagram_comparisons_iff t.graph C i.data j.data _).trans
    (and_congr_right fun _ => (e.completion_check_iff d v t.graph p.1).symm)

variable (J : Catalogue I) (M : Catalogue P) (eq : TheoryEquality L)
variable (witnesses : Batch (Choice U))

/-- Theorem 23.2 for a given renamed native functor, identification and
selected witness. The actual traversal contains their joint representative
if and only if the original rules and all renamed observations are respected. -/
theorem completion_in_run_iff (p : e.Completion d F × Choice U') :
    let H := v.diagramRestrictions t.graph O C h
    (∃ u ∈ (Search.completion F t J M eq witnesses H).output.objects.values,
      (e.completionRecords d H q U' u).val = p) ↔
      O.valid ((e.completionEquiv d F).symm p.1,(choicesEquiv q).symm p.2) ∧
      e.completionTest d v t.graph p.1 = true := by
  refine Iff.trans ?_ (e.completion_record_iff d v h q t p)
  constructor
  · rintro ⟨u,_,rfl⟩
    exact (e.completionRecords d (v.diagramRestrictions t.graph O C h) q U' u).property
  · intro hp
    obtain ⟨u,hu,k⟩ := e.completion_represented d (v.diagramRestrictions t.graph O C h)
      q t J M eq witnesses (U' := U') ⟨p,hp⟩
    exact ⟨u,hu,congrArg Subtype.val k⟩

/-- Theorem 23.2 for every comparison of two representatives. The computed Hom
retains precisely the actual squares with their particular witness bijections
satisfying all the original procedures and the renamed observation tests. -/
theorem completion_arrow_in_run_iff (p : e.CompletionSquare d i.data.1 j.data.1 ×
    (choicesEquiv (W' := U') q i.data.2 ⟶ choicesEquiv q j.data.2)) :
    let H := v.diagramRestrictions t.graph O C h
    (∃ u ∈ ((Search.completion F t J M eq witnesses H).output.arrows i j).values,
      (e.completionHom d H q names i j u).val = p) ↔
      (C i.data j.data).valid ((e.completionSquares d i.data.1 j.data.1).symm p.1,
        (witnessEquiv q names i.data.2 j.data.2).symm p.2) ∧
      e.completionCheck d v t.graph p.1 = true := by
  refine Iff.trans ?_ (e.completion_comparison_iff d v h q names t i j p)
  constructor
  · rintro ⟨u,_,rfl⟩
    exact (e.completionHom d (v.diagramRestrictions t.graph O C h) q names i j u).property
  · intro hp
    obtain ⟨u,hu,k⟩ := e.completion_arrow d (v.diagramRestrictions t.graph O C h)
      q names i j t J M eq witnesses ⟨p,hp⟩
    exact ⟨u,hu,congrArg Subtype.val k⟩

end Records

end SHIGURE.FiniteDetermination.Search.Alias.Carriers
