import Formal.SHIGURE.Part7.LocalReconstruction.RepairRuleTables

/-! # Complete tables of reidentifications in Theorem 22.5

## Implementation notes

Start with a graph on every vertex carrier, including isolated vertices.
Check equivariance, the named edge squares and the fixed origins. The two
admissible endpoint records imply the reference squares on forbidden edges.
These induce the zero differential condition of (22.7).

The composition is relational composition of the actual graphs, as in
(22.1). No isomorphism or translation property is postulated on a graph.
Every inverse is recovered from the component at zero using the regular
action in Proposition 11.5a.
-/

namespace SHIGURE.Reconstruction.RepairRule

open CategoryTheory Quiver SHIGURE.Ariadne ActionData ActionRule

attribute [local instance] ActionRule.output

universe u v w t i j m n s r l o d

variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {H : Frame K R}
  {L : Layout K} {S T : Set L.Candidate} {I : Type l} {J : I → Type o} {W : Type d}

namespace Table

/-- Comparison graphs are tested on all inputs before any vertex vector is extracted. -/
structure Hom (A B : Table H L S J) where
  /-- Finite graphs of every primitive vertex component. -/
  graph : MapTable R.A R.A
  /-- The comparison respects the external action. -/
  equivariant : ∀ v g b, graph.apply v (g + b) = g + graph.apply v b
  /-- The original square on each named edge. -/
  square : ∀ (e : Edge V) b,
    graph.apply e.2.1 (A.ops.apply e b) = B.ops.apply e (graph.apply e.1 b)
  /-- The fixed vertices retain their origins. -/
  pointed : ∀ x ∈ L.P.vertices, graph.apply x 0 = 0

variable {A B C : Table H L S J}

namespace Hom

/-- The finite graphs are separated by their values. -/
@[ext] theorem ext {f g : Hom A B} (h : ∀ x b, f.graph.apply x b = g.graph.apply x b) :
    f = g := by
  have e := MapTable.ext h
  cases f
  cases g
  cases e
  rfl

/-- The assembled comparison of primitive regular operations, with every component. -/
noncomputable def raw (f : Hom A B) : RegularMap R A.ops.apply B.ops.apply :=
  ⟨f.graph.apply, f.equivariant, f.square⟩

/-- Reading the graphs of a regular comparison that fixes each prescribed origin. -/
def ofMap (f : RegularMap R A.ops.apply B.ops.apply) (h : f.Pointed L) : Hom A B where
  graph := MapTable.read f.app
  equivariant x g b := by simp only [MapTable.apply_read, f.equivariant]
  square e b := by simp only [MapTable.apply_read, f.square]
  pointed x hx := (MapTable.apply_read f.app x 0).trans (h x hx)

/-- The graph test describes the original comparison subgroupoid exactly. -/
noncomputable def regularEquiv (A B : Table H L S J) :
    Hom A B ≃ {f : RegularMap R A.ops.apply B.ops.apply // f.Pointed L} where
  toFun f := ⟨f.raw, f.pointed⟩
  invFun f := ofMap f.val f.property
  left_inv f := ext fun x b => MapTable.apply_read f.raw.app x b
  right_inv f := Subtype.ext (RegularMap.offset_injective
    (funext fun x => MapTable.apply_read f.val.app x 0))

/-- The forbidden reference square follows from the checked graph laws at the endpoints. -/
theorem reference (f : Hom A B) (e : L.Candidate) (he : e ∉ S) (x : R.A e.val.1) :
    f.graph.apply e.val.2.1 (R.edgeRho e.val x) =
      R.edgeRho e.val (f.graph.apply e.val.1 x) := by
  have h := f.square e.val x
  rw [A.valid.pinned.2 e he, B.valid.pinned.2 e he] at h
  exact h

/-- Equivariance implies that the vertex graph is translation by its value at zero. -/
theorem translation (f : Hom A B) (x : V) (b : R.A x) :
    f.graph.apply x b = b + f.graph.apply x 0 :=
  f.raw.translation x b

/-- Equality at all origins already separates the comparison graphs. -/
theorem ext_zero {f g : Hom A B} (h : ∀ x, f.graph.apply x 0 = g.graph.apply x 0) :
    f = g := by
  apply ext
  intro x b
  rw [translation, translation g, h]

/-- The identity has the graph of the identity at every vertex. -/
def identity (A : Table H L S J) : Hom A A where
  graph := MapTable.read fun _ x => x
  equivariant _ _ _ := by simp only [MapTable.apply_read]
  square _ _ := by simp only [MapTable.apply_read]
  pointed _ _ := by rw [MapTable.apply_read]

/-- Equation (22.1) for the finite graph of a composite. -/
def compose (f : Hom A B) (g : Hom B C) : Hom A C where
  graph := f.graph.comp g.graph
  equivariant _ _ _ := by simp only [MapTable.apply_comp, f.equivariant, g.equivariant]
  square _ _ := by simp only [MapTable.apply_comp, f.square, g.square]
  pointed x hx := by rw [MapTable.apply_comp, f.pointed x hx, g.pointed x hx]

/-- Recover the inverse graph from the translation at the origin. -/
noncomputable def reverse (f : Hom A B) : Hom B A :=
  ofMap f.raw.reverse fun x hx => sub_eq_zero.mpr (f.pointed x hx).symm

/-- Identity components are the original points. -/
theorem identity_apply (A : Table H L S J) (x : V) (b : R.A x) :
    (identity A).graph.apply x b = b := by
  change (MapTable.read (fun _ a => a) : MapTable R.A R.A).apply x b = b
  rw [MapTable.apply_read]

/-- The existential middle value in (22.1) reconstructs ordinary function composition. -/
theorem compose_apply (f : Hom A B) (g : Hom B C) (x : V) (b : R.A x) :
    (compose f g).graph.apply x b = g.graph.apply x (f.graph.apply x b) :=
  MapTable.apply_comp f.graph g.graph x b

/-- The inverse subtracts the entire vertex parameter. -/
theorem reverse_apply (f : Hom A B) (x : V) (b : R.A x) :
    f.reverse.graph.apply x b = b - f.graph.apply x 0 :=
  MapTable.apply_read f.raw.reverse.app x b

end Hom

/-- The local comparison groupoid of Theorem 22.5, retaining distinct reidentifications. -/
noncomputable instance : Groupoid (Table H L S J) where
  Hom := Hom
  id := Hom.identity
  comp := Hom.compose
  inv := Hom.reverse
  id_comp f := Hom.ext fun x b => by rw [Hom.compose_apply, Hom.identity_apply]
  comp_id f := Hom.ext fun x b => by rw [Hom.compose_apply, Hom.identity_apply]
  assoc f g h := Hom.ext fun x b => by simp only [Hom.compose_apply]
  inv_comp f := Hom.ext fun x b => by
    rw [Hom.compose_apply, Hom.reverse_apply, Hom.identity_apply, Hom.translation, sub_add_cancel]
  comp_inv f := Hom.ext fun x b => by
    rw [Hom.compose_apply, Hom.reverse_apply, Hom.identity_apply, Hom.translation,
      add_sub_cancel_right]

/-- Identity on the recovered functions.
Simplification removes the identity graph application. -/
@[simp] theorem id_apply (A : Table H L S J) (x : V) (b : R.A x) :
    (Hom.graph (𝟙 A)).apply x b = b := Hom.identity_apply A x b

/-- Reading a composite gives the composite on the entire carrier.
Simplification replaces an applied composite by nested applications to the two factors. -/
@[simp] theorem comp_apply (f : A ⟶ B) (g : B ⟶ C) (x : V) (b : R.A x) :
    (f ≫ g).graph.apply x b = g.graph.apply x (f.graph.apply x b) :=
  Hom.compose_apply f g x b

/-- The graph law (22.1) applies even to an infinite vertex carrier. -/
theorem comp_graph (f : A ⟶ B) (g : B ⟶ C) (x : V) (b z : R.A x) :
    (f ≫ g).graph.graph x b z ↔ ∃ y, f.graph.graph x b y ∧ g.graph.graph x y z :=
  MapTable.graph_comp f.graph g.graph x b z

/-- The entire inverse graph is determined by the vertices at zero. -/
theorem inv_apply (f : A ⟶ B) (x : V) (b : R.A x) :
    (Groupoid.inv f).graph.apply x b = b - f.graph.apply x 0 :=
  Hom.reverse_apply f x b

/-- Transporting an endpoint along equality leaves the actual vertex value unchanged.
Simplification removes the transport graph application. -/
@[simp] theorem eqToHom_apply (h : A = B) (x : V) (b : R.A x) :
    (eqToHom h).graph.apply x b = b := by
  subst B
  exact id_apply A x b

/-- All homs correspond bijectively to admissible comparisons in Proposition 11.5a. -/
noncomputable def homEquiv (c : W ≃ (∀ i, J i)) (A B : Table H L S J) :
    (A ⟶ B) ≃ (assemble c A ⟶ assemble c B) :=
  (Hom.regularEquiv A B).trans (ActionRule.comparisonEquiv (assemble c A) (assemble c B)).symm

/-- Theorem 22.5 on each hom, with all parameters in (22.7) and no change of label required. -/
noncomputable def solutionHomEquiv (A B : Table H L S J) :
    (A ⟶ B) ≃ (A.valid.solution ⟶ B.valid.solution) :=
  (Hom.regularEquiv A B).trans (RegularMap.comparisonEquiv A.valid B.valid)

/-- The extracted vector is given componentwise by the values at the origins. -/
theorem solutionHom_zero (f : A ⟶ B) (x : V) :
    ((solutionHomEquiv A B f).b.val x) = f.graph.apply x 0 := rfl

/-- Inverse reading of a translation includes its value on every input. -/
theorem solutionHom_restore (g : A.valid.solution ⟶ B.valid.solution) (x : V) (b : R.A x) :
    ((solutionHomEquiv A B).symm g).graph.apply x b = b + g.b.val x := by
  rw [Hom.translation, ← solutionHom_zero, Equiv.apply_symm_apply]

/-- All three conditions in (22.7) follow from the primitive table tests alone. -/
theorem translation_conditions (f : A ⟶ B) :
    B.valid.solution.h.val = A.valid.solution.h.val + R.d0 f.raw.offset ∧
    (∀ x ∈ L.P.vertices, f.raw.offset x = 0) ∧
    (∀ e : L.Candidate, e ∉ S → R.d0 f.raw.offset e.val = 0) :=
  ⟨f.raw.read_eq_add_d0 B.valid.equivariant, f.pointed,
    f.raw.forbidden_zero f.pointed A.valid B.valid⟩

end Table

end SHIGURE.Reconstruction.RepairRule
