import Formal.SHIGURE.Part7.FiniteDetermination.FixedValueActions
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationDiagramTypes

/-! # Fixed observation and parameter values in diagram completion (Theorem 23.2)

## Implementation notes

The fixed shape of Definition 8.11 and the fixed sorts of Chapters 7 and 22
are independent. In particular, a comparison can move a prescribed value at a
vertex outside the fixed shape. Test the generators of **both** presentations,
both directions at every fixed identification and both directions at every
component of a comparison. The resulting criterion uses the action of the
actual functors on all quotient arrows. Traversing the arrows themselves would
require an extra finiteness hypothesis even on a free loop.

The procedures for admissibility, evaluation and comparison act on the
original tables. Their groupoid laws are needed only on the fixed-value
objects and maps. This permits an input rule defined in the fixed mode
without imposing closure on its extension to unrestricted tables.
-/

universe u v w r s t z k l b c m

namespace SHIGURE.FiniteDetermination.Search.ValueNames

open CategoryTheory Observation Labeling Presentation

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}
variable {P : Type r} [Groupoid.{s} P] {V : Type t} [Quiver.{z} V]
variable {W : Type k} [Quiver.{l} W]
variable {D : Diagram L P V} {R : HomRel (Paths V)} {K : HomRel (Paths W)}
variable {ι : Shape K ⥤ Shape R} {F : D.Fixed ι}
variable (d : ValueNames.{u,v,w,m} L) (G : Generators V)

/-- Theorem 23.2, generator test for a presented diagram. A name assigned to a
state survives any quotient arrow as soon as it survives the named edges.
No enumeration of paths or of the relations of the fixed shape is used. -/
theorem keeps_of_edges {N : Type m} (X : Shape R ⥤ TotalModel.{u})
    (name : ∀ a, Total.States (X.obj a) → Option N)
    (h : ∀ (e : Generators.Edge V) x n, name (vertex R e.1) x = some n →
      name (vertex R e.2.1) (Total.action (X.map (edge R e.2.2)) x) = some n)
    {a b : Shape R} (f : a ⟶ b) :
    ∀ x n, name a x = some n → name b (Total.action (X.map f) x) = some n := by
  induction f using CategoryTheory.Quotient.induction with
  | h p =>
    induction p using Paths.induction with
    | id =>
      rw [(CategoryTheory.Quotient.functor R).map_id, X.map_id, Total.action_id]
      exact fun _ _ hx => hx
    | comp p e ih =>
      rw [Functor.map_comp, Functor.map_comp, Total.action_comp]
      exact fun x n hx => h ⟨_,_,e⟩ _ n (ih x n hx)

/-- The finite fixed-sort conditions of Theorem 23.2 on a completion
before the independently prescribed admissibility and evaluation tests. -/
def DiagramValid (x : F.Solution) : Prop :=
  (∀ e : Generators.Edge V, d.Keeps (x.raw.ambient.node e.1).index
    (x.raw.ambient.node e.2.1).index (x.raw.ambient.raw.act e)) ∧
  (∀ e : Generators.Edge W, d.Keeps (F.values.node e.1).index
    (F.values.node e.2.1).index (F.values.act e)) ∧
  ∀ a, d.Preserves (x.raw.ident a)

/-- Execute the object test on the two independent generator inventories
and every fixed vertex, including isolated vertices. -/
def diagramTest (x : F.Solution) : Bool :=
  (G.edges.values.all fun e => d.test (x.raw.ambient.node e.1).index
    (x.raw.ambient.node e.2.1).index (x.raw.ambient.raw.act e)) &&
  ((F.graph.edges.values.all fun e => d.test (F.values.node e.1).index
    (F.values.node e.2.1).index (F.values.act e)) &&
    F.graph.vertices.values.all fun a => d.check (x.raw.ident a))

/-- The finite procedures decide exactly the three conditions of `DiagramValid`. -/
theorem diagram_test_iff (x : F.Solution) :
    d.diagramTest G x = true ↔ d.DiagramValid x := by
  rw [diagramTest, Bool.and_eq_true, Bool.and_eq_true, all_iff, all_iff, all_iff]
  exact and_congr (forall_congr' fun _ => d.test_iff _ _ _)
    (and_congr (forall_congr' fun _ => d.test_iff _ _ _)
      (forall_congr' fun _ => d.check_iff _))

/-- Theorem 23.2 on the actual diagram and its natural identification.
This tests the action on every morphism and on both directions of every
component of the chosen natural isomorphism. -/
def FixesCompletion (F : D.Fixed ι) (X : D.Solution R) (α : ι ⋙ X.diagram ≅ F.diagram) : Prop :=
  (∀ (a b : V) (p : vertex R a ⟶ vertex R b),
    d.Keeps (X.node a).index (X.node b).index (Total.action (X.diagram.map p))) ∧
  (∀ (a b : W) (p : vertex K a ⟶ vertex K b),
    d.Keeps (F.values.node a).index (F.values.node b).index (Total.action (F.diagram.map p))) ∧
  ∀ a : W, d.Keeps (X.node (atVertex ι a)).index (F.values.node a).index
    (Total.action (α.app (vertex K a)).hom) ∧
    d.Keeps (F.values.node a).index (X.node (atVertex ι a)).index
      (Total.action (α.app (vertex K a)).inv)

/-- Theorem 23.2 for objects. Reading just the two finite presentations
is equivalent to fixing the designated values in the actual completion. -/
theorem diagram_valid_iff (x : F.Solution) :
    d.DiagramValid x ↔ d.FixesCompletion F x.raw.ambient x.identification := by
  constructor
  · rintro ⟨h,g,i⟩
    refine ⟨fun a b p => ?_, fun a b p => ?_, i⟩
    · refine keeps_of_edges x.raw.ambient.diagram
        (fun a => d.name (x.raw.ambient.node a.as).index) ?_ p
      intro e
      rw [x.raw.ambient.edge_action e]
      exact h e
    · refine keeps_of_edges F.diagram (fun a => d.name (F.values.node a.as).index) ?_ p
      intro e
      rw [F.edge_action e]
      exact g e
  · rintro ⟨h,g,i⟩
    refine ⟨fun e => ?_, fun e => ?_, i⟩
    · rw [← x.raw.ambient.edge_action e]
      exact h _ _ _
    · rw [← F.edge_action e]
      exact g _ _ _

variable {x y z : F.Solution}

/-- The comparison test of Theorem 23.2 uses both state maps at *all*
vertices of the ambient diagram, irrespective of the fixed shape. -/
def DiagramPreserves (f : x ⟶ y) : Prop :=
  ∀ a, d.Preserves (f.val.val.2 a)

/-- Compute the fixed-sort test on the finite list of comparison components. -/
def diagramCheck (f : x ⟶ y) : Bool :=
  G.vertices.values.all fun a => d.check (f.val.val.2 a)

/-- The finite check is exact even if the comparison has repeated type labels. -/
theorem diagram_check_iff (f : x ⟶ y) :
    d.diagramCheck G f = true ↔ d.DiagramPreserves f :=
  (all_iff _ _).trans (forall_congr' fun _ => d.check_iff _)

/-- The semantic test on a full native comparison of Definition 8.11,
including both directions on the designated sorts. -/
def FixesSquare (p : Diagram.Fixed.Solution.NativeSquare x y) : Prop :=
  ∀ a : V, d.Keeps (x.raw.ambient.node a).index (y.raw.ambient.node a).index
    (Total.action (p.2.val.fst.iso.app (vertex R a)).hom) ∧
    d.Keeps (y.raw.ambient.node a).index (x.raw.ambient.node a).index
      (Total.action (p.2.val.fst.iso.app (vertex R a)).inv)

/-- Read the actual isomorphisms supplied by the full native Hom equivalence. -/
theorem diagram_preserves_iff (f : x ⟶ y) :
    d.DiagramPreserves f ↔ d.FixesSquare (Diagram.Fixed.Solution.homEquiv x y f) :=
  Iff.rfl

/-- The returned identity has the identity action on all named states. -/
theorem diagram_preserves_id (x : F.Solution) : d.DiagramPreserves (𝟙 x) :=
  fun a => d.preserves_id (x.raw.ambient.node a)

/-- Interchanging both component maps preserves the comparison test. -/
theorem diagram_preserves_inv {f : x ⟶ y} (h : d.DiagramPreserves f) :
    d.DiagramPreserves (Groupoid.inv f) :=
  fun a => d.preserves_inv (h a)

/-- The computed componentwise composite again satisfies both checks. -/
theorem diagram_preserves_comp {f : x ⟶ y} {g : y ⟶ z}
    (hf : d.DiagramPreserves f) (hg : d.DiagramPreserves g) :
    d.DiagramPreserves (f ≫ g) :=
  fun a => d.preserves_comp (hf a) (hg a)

section Restrictions

variable {B : Type b} [Groupoid.{c} B] (O : ObjectTests (F.Solution × B))
variable (C : ∀ x y : F.Solution × B, ComparisonTests ((x.1 ⟶ y.1) × (x.2 ⟶ y.2)))

/-- The groupoid assumptions of Definition 8.1 on the given comparison rule
in the actual fixed mode. Only the original tests occur in the conclusions.
Closure of the fixed-value test itself was proved componentwise above. -/
structure DiagramLaws : Prop where
  /-- Identity is allowed at each admissible fixed-value record. -/
  refl : ∀ {x}, O.valid x → d.DiagramValid x.1 → (C x x).valid (𝟙 _, 𝟙 _)
  /-- The rule is closed under composition on the prescribed objects and arrows. -/
  trans : ∀ {x y z}, O.valid x → O.valid y → O.valid z →
    d.DiagramValid x.1 → d.DiagramValid y.1 → d.DiagramValid z.1 →
    ∀ f g, (C x y).valid f → (C y z).valid g →
      d.DiagramPreserves f.1 → d.DiagramPreserves g.1 →
      (C x z).valid (f.1 ≫ g.1, f.2 ≫ g.2)
  /-- The rule admits the inverse correspondence in the same mode. -/
  symm : ∀ {x y}, O.valid x → O.valid y → d.DiagramValid x.1 → d.DiagramValid y.1 →
    ∀ f, (C x y).valid f → d.DiagramPreserves f.1 →
      (C y x).valid (Groupoid.inv f.1, Groupoid.inv f.2)

/-- Add the finite fixed-value procedure to object admissibility, keeping
the independent evaluation procedure and its separate failure tag. -/
def diagramObjects : ObjectTests (F.Solution × B) where
  admissible := {
    condition := fun x => d.DiagramValid x.1 ∧ O.admissible.condition x
    test := fun x => d.diagramTest G x.1 && O.admissible.test x
    correct := fun x => by rw [Bool.and_eq_true, d.diagram_test_iff, O.admissible.correct] }
  evaluation := O.evaluation

omit [Groupoid B] in
/-- The augmented object procedure imposes precisely the extra fixed-value condition. -/
theorem diagram_objects_iff (x : F.Solution × B) :
    (d.diagramObjects G O).valid x ↔ O.valid x ∧ d.DiagramValid x.1 :=
  ⟨fun h => ⟨⟨h.1.2,h.2⟩,h.1.1⟩, fun h => ⟨⟨h.2,h.1.1⟩,h.1.2⟩⟩

/-- Attach both fixed-value checks to comparison admissibility. Parameter
and witness tests still receive the original pair of comparison tables. -/
def diagramComparisons (x y : F.Solution × B) :
    ComparisonTests ((x.1 ⟶ y.1) × (x.2 ⟶ y.2)) where
  comparison := {
    condition := fun f => d.DiagramPreserves f.1 ∧ (C x y).comparison.condition f
    test := fun f => d.diagramCheck G f.1 && (C x y).comparison.test f
    correct := fun f => by rw [Bool.and_eq_true, d.diagram_check_iff, (C x y).comparison.correct] }
  parameter := (C x y).parameter
  witness := (C x y).witness

/-- Read all original comparison conditions and the new bidirectional test. -/
theorem diagram_comparisons_iff (x y : F.Solution × B) (f) :
    (d.diagramComparisons G C x y).valid f ↔ (C x y).valid f ∧ d.DiagramPreserves f.1 :=
  ⟨fun h => ⟨⟨h.1.2,h.2⟩,h.1.1⟩, fun h => ⟨⟨h.2,h.1.1⟩,h.1.2⟩⟩

/-- Theorem 23.2, executable input to `Diagram.FixedTypes.run`. Every
groupoid operation combines the input rule on its stated range with the
proved componentwise closure of the two fixed-value checks. -/
def diagramRestrictions (h : d.DiagramLaws O C) : Restrictions F.Solution B where
  objects := d.diagramObjects G O
  compare := d.diagramComparisons G C
  refl {x} hx := by
    obtain ⟨a,b⟩ := (d.diagram_objects_iff G O x).mp hx
    exact (d.diagram_comparisons_iff G C x x _).mpr
      ⟨h.refl a b,d.diagram_preserves_id x.1⟩
  trans {x y z} hx hy hz f g hf hg := by
    obtain ⟨a,a'⟩ := (d.diagram_objects_iff G O x).mp hx
    obtain ⟨b,b'⟩ := (d.diagram_objects_iff G O y).mp hy
    obtain ⟨c,c'⟩ := (d.diagram_objects_iff G O z).mp hz
    obtain ⟨p,p'⟩ := (d.diagram_comparisons_iff G C x y f).mp hf
    obtain ⟨q,q'⟩ := (d.diagram_comparisons_iff G C y z g).mp hg
    exact (d.diagram_comparisons_iff G C x z _).mpr
      ⟨h.trans a b c a' b' c' f g p q p' q',d.diagram_preserves_comp p' q'⟩
  symm {x y} hx hy f hf := by
    obtain ⟨a,a'⟩ := (d.diagram_objects_iff G O x).mp hx
    obtain ⟨b,b'⟩ := (d.diagram_objects_iff G O y).mp hy
    obtain ⟨p,p'⟩ := (d.diagram_comparisons_iff G C x y f).mp hf
    exact (d.diagram_comparisons_iff G C y x _).mpr
      ⟨h.symm a b a' b' f p p',d.diagram_preserves_inv p'⟩

variable (H : Restrictions F.Solution B)

/-- A rule defined already on the unrestricted groupoid needs no further
closure input to be used in the mode of Chapters 7 and 22. -/
theorem diagram_laws : d.DiagramLaws H.objects H.compare where
  refl a _ := H.refl a
  trans a b c _ _ _ f g p q _ _ := H.trans a b c f g p q
  symm a b _ _ f p _ := H.symm a b f p

/-- Extend any existing completion problem by the fixed-value conditions
without modifying its parameter, witness or evaluation procedures. -/
def withDiagramValues : Restrictions F.Solution B :=
  d.diagramRestrictions G H.objects H.compare (d.diagram_laws H)

/-- In the extended groupoid one can forget the prescribed identities
while keeping the entire original record and its witness correspondence. -/
def forgetDiagramValues : (d.withDiagramValues G H).Record ⥤ H.Record where
  obj x := ⟨x.data, ((d.diagram_objects_iff G H.objects x.data).mp x.valid).1⟩
  map {x y} f :=
    ⟨f.val, ((d.diagram_comparisons_iff G H.compare x.data y.data f.val).mp f.property).1⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The forgetful functor for `withDiagramValues` loses no record data. -/
theorem forget_diagram_values_obj (x : (d.withDiagramValues G H).Record) :
    ((d.forgetDiagramValues G H).obj x).data = x.data := rfl

/-- The comparison component and the witness bijection remain unchanged. -/
theorem forget_diagram_values_map {x y : (d.withDiagramValues G H).Record} (f : x ⟶ y) :
    ((d.forgetDiagramValues G H).map f).val = f.val := rfl

end Restrictions

end SHIGURE.FiniteDetermination.Search.ValueNames
