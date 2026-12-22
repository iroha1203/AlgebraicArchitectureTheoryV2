import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationDiagrams

/-! # Full comparison groupoids of tabulated diagrams (Theorem 23.2)

For each allowed comparison of diagram types, the vertex tables are
enumerated independently. The commuting squares are checked on the
generators. Naturality then extends to the entire presented category.

## Implementation notes

Naturality of a composite follows from the squares for its generating arrows. This
provides the full Hom required by Theorem 23.2 without traversing every path, a
procedure that would diverge on a free loop.
-/

universe u v w r s t z

namespace SHIGURE.FiniteDetermination.Search

open CategoryTheory Observation Labeling Presentation

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}
variable {P : Type r} [Groupoid.{s} P] {V : Type t} [Quiver.{z} V]
variable {D : Diagram L P V} {R : HomRel (Paths V)}

namespace Presentation

/-- Assemble the generator family before specializing to total models.
Using the same edge index as the test avoids repeated reduction of the
quotient path functor while checking the dependent pair projections. -/
def assembleEdges {C : Type*} [Category* C] (F G : Shape R ⥤ C)
    (v : ∀ a, F.obj (vertex R a) ≅ G.obj (vertex R a))
    (t : ∀ e : Generators.Edge V, F.map (edge R e.2.2) ≫ (v e.2.1).hom =
      (v e.1).hom ≫ G.map (edge R e.2.2)) : F ≅ G :=
  comparisonEquiv F G ⟨v, fun a b e => t ⟨a,b,e⟩⟩

/-- Read back exactly the designated isomorphism, including its inverse. -/
theorem assembleEdges_app {C : Type*} [Category* C] (F G : Shape R ⥤ C)
    (v : ∀ a, F.obj (vertex R a) ≅ G.obj (vertex R a))
    (t : ∀ e : Generators.Edge V, F.map (edge R e.2.2) ≫ (v e.2.1).hom =
      (v e.1).hom ≫ G.map (edge R e.2.2)) (a : V) :
    (assembleEdges F G v t).app (vertex R a) = v a := rfl

end Presentation

namespace Diagram.Solution

variable (x y : D.Solution R)

/-- An allowed global type comparison and arbitrary declared vertex comparisons. -/
abbrev Pair :=
  (x.raw.tag ⟶ y.raw.tag) × (∀ a, x.node a ⟶ y.node a)

/-- Exhaust all possible named comparisons and their inverse vertex tables. -/
def pairs (G : Generators V) (J : Catalogue I) (K : Catalogue P) : Enumeration (x.Pair y) :=
  letI := G.vertexEq
  product (K.comparisons _ _) (G.vertices.pi fun a => Node.arrows J (x.node a) (y.node a))

/-- The state action of the reconstructed generating arrow. -/
theorem edge_action (e : Generators.Edge V) :
    Total.action (x.diagram.map (edge R e.2.2)) = x.raw.act e := by
  rw [x.diagram_edge]
  rfl

/-- The same arrow has precisely the specified theory translation. -/
theorem edge_base (e : Generators.Edge V) :
    (x.diagram.map (edge R e.2.2)).base = Theory.ofInterpretation (D.word x.raw.tag e) := by
  rw [x.diagram_edge]
  rfl

variable {x y} {z : D.Solution R}

/-- Keep the global type correspondence and all its prescribed projections. -/
def typed (f : x.Pair y) : Prop :=
  ∀ a, (f.2 a).1 = (D.index a).map f.1

/-- Naturality for one generator in the actual diagram category. -/
def commutes (f : x.Pair y) (e : Generators.Edge V) : Prop :=
  x.diagram.map (edge R e.2.2) ≫ (Node.realize (f.2 e.2.1)).hom =
    (Node.realize (f.2 e.1)).hom ≫ y.diagram.map (edge R e.2.2)

/-- Check both ways around the square by direct evaluation. -/
def states (f : x.Pair y) (e : Generators.Edge V) : Bool :=
  (D.input x.raw.tag e.1).same (D.input y.raw.tag e.2.1)
    (Node.forward (f.2 e.2.1) ∘ x.raw.act e)
    (y.raw.act e ∘ Node.forward (f.2 e.1))

/-- Both components of the semantic equation follow after verifying the type projections. -/
theorem states_iff (f : x.Pair y) (h : typed f) (e : Generators.Edge V) :
    states f e = true ↔ commutes f e := by
  rw [states, Inventory.same_iff, commutes, Total.eq_iff, Total.action_comp, Total.action_comp,
    x.edge_action, y.edge_action]
  have th : (x.diagram.map (edge R e.2.2)).base ≫ (Node.realize (f.2 e.2.1)).hom.base =
      (Node.realize (f.2 e.1)).hom.base ≫ (y.diagram.map (edge R e.2.2)).base := by
    rw [x.edge_base, y.edge_base, Node.realize_base, Node.realize_base, h, h]
    exact (D.square f.1 e).symm
  exact (and_iff_right th).symm

/-- All generator tests, with independent type and state failure tags. -/
def inspect (G : Generators V) (J : Catalogue I) (x y : D.Solution R) :
    Scan (fun f : x.Pair y => typed f ∧ ∀ e, commutes f e) :=
  letI := J.equal
  let a : Scan (fun f : x.Pair y => typed f) := Scan.test .theory
    (fun f => G.vertices.values.all fun v =>
      @decide _ (J.equal _ _ (f.2 v).1 ((D.index v).map f.1)))
    (fun _ => (all_iff _ _).trans (forall_congr' fun _ => decide_eq_true_iff))
  let b : Scan (fun f : x.Pair y => ∀ e, states f e = true) :=
    Scan.test .naturality (fun f => G.edges.values.all (states f)) (fun _ => all_iff _ _)
  (a.both b).iff fun f => and_congr_right fun h => forall_congr' (states_iff f h)

/-- All surviving generator squares. -/
abbrev Comparison (x y : D.Solution R) :=
  {f : x.Pair y // typed f ∧ ∀ e, commutes f e}

/-- A candidate with an actual natural isomorphism having its calculated
components passes every generator equation. -/
theorem passes (f : x.Pair y) (iso : x.diagram ≅ y.diagram)
    (h : ∀ a, Node.realize (f.2 a) = iso.app (vertex R a)) :
    ∀ e, commutes f e := by
  intro e
  unfold commutes
  rw [h, h]
  exact iso.hom.naturality (edge R e.2.2)

/-- Extend every surviving comparison to a natural isomorphism of the whole diagram. -/
noncomputable def realize (f : Comparison x y) : x.diagram ≅ y.diagram :=
  assembleEdges x.diagram y.diagram (fun a => Node.realize (f.val.2 a)) f.property.2

/-- Readback at each vertex still has exactly the original two maps. -/
theorem realize_app (f : Comparison x y) (a : V) :
    (realize f).app (vertex R a) = Node.realize (f.val.2 a) := rfl

/-- Every comparison of the original diagrams over the designated theory components. -/
noncomputable abbrev NativeSquare (x y : D.Solution R) :=
  Σ g : x.raw.tag ⟶ y.raw.tag, {i : x.diagram ≅ y.diagram //
    ∀ a : V, (i.app (vertex R a)).hom.base = (L.theoryIso ((D.index a).map g)).hom}

/-- Recover all of the finite components from a native comparison. -/
noncomputable def recoverPair (p : NativeSquare x y) : x.Pair y :=
  ⟨p.1, fun a => ⟨(D.index a).map p.1,
    (L.isoEquiv ((D.index a).map p.1) (x.node a).value (y.node a).value).symm
      ⟨p.2.val.app (vertex R a),p.2.property a⟩⟩⟩

/-- Recovery of a comparison does not modify its vertex isomorphism. -/
theorem recover_component (p : NativeSquare x y) (a : V) :
    Node.realize ((recoverPair p).2 a) = p.2.val.app (vertex R a) :=
  congrArg Subtype.val ((L.isoEquiv ((D.index a).map p.1)
    (x.node a).value (y.node a).value).apply_symm_apply ⟨_, p.2.property a⟩)

/-- Map the retained comparison to its independent semantic specification. -/
noncomputable def square (f : Comparison x y) : NativeSquare x y :=
  ⟨f.val.1, realize f, fun a => by
    rw [realize_app, Node.realize_base, f.property.1 a]⟩

/-- The comparison search recovers every natural isomorphism over each allowed type,
in both directions and with all vertex data. -/
noncomputable def squareEquiv (x y : D.Solution R) : Comparison x y ≃ NativeSquare x y where
  toFun := square
  invFun p := ⟨recoverPair p, fun _ => rfl,
    passes (recoverPair p) p.2.val (recover_component p)⟩
  left_inv f := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext a
    exact Node.ext (f.property.1 a).symm
      (congrArg (fun i : (x.node a).obj ≅ (y.node a).obj => Total.action i.hom)
        (recover_component (square f) a))
  right_inv p := by
    apply congrArg (Sigma.mk p.1)
    apply Subtype.ext
    apply Iso.ext
    apply NatTrans.ext
    funext a
    exact congrArg Iso.hom (recover_component p a.as)

/-- The identity comparison is computed at each vertex. -/
def identity (x : D.Solution R) : Comparison x x := by
  refine ⟨⟨𝟙 _,fun a => Node.identity (x.node a)⟩, fun a => ((D.index a).map_id _).symm, ?_⟩
  exact passes _ (Iso.refl x.diagram) (fun a => Node.realize_identity (x.node a))

/-- Composition is the prescribed composition of type labels and vertex tables. -/
def compose (f : Comparison x y) (g : Comparison y z) : Comparison x z := by
  refine ⟨⟨f.val.1 ≫ g.val.1, fun a => f.val.2 a ≫ g.val.2 a⟩, ?_, ?_⟩
  · intro a
    exact (congrArg₂ (fun b c => b ≫ c) (f.property.1 a) (g.property.1 a)).trans
      ((D.index a).map_comp _ _).symm
  · exact passes _ (realize f ≪≫ realize g)
      (fun a => Node.realize_compose (f.val.2 a) (g.val.2 a))

/-- Every inverse table computed at the vertices is natural again. -/
def reverse (f : Comparison x y) : Comparison y x := by
  refine ⟨⟨Groupoid.inv f.val.1, fun a => Groupoid.inv (f.val.2 a)⟩, ?_, ?_⟩
  · intro a
    change Groupoid.inv (f.val.2 a).1 = (D.index a).map (Groupoid.inv f.val.1)
    rw [f.property.1 a, Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, (D.index a).map_inv]
  · exact passes _ (realize f).symm (fun a => Node.realize_reverse (f.val.2 a))

/-- The executable comparison groupoid of complete diagrams. -/
instance : Groupoid (D.Solution R) where
  Hom := Comparison
  id := identity
  comp := compose
  inv := reverse
  id_comp f := Subtype.ext (Prod.ext (Category.id_comp f.val.1)
    (funext fun a => Category.id_comp (f.val.2 a)))
  comp_id f := Subtype.ext (Prod.ext (Category.comp_id f.val.1)
    (funext fun a => Category.comp_id (f.val.2 a)))
  assoc f g h := Subtype.ext (Prod.ext (Category.assoc f.val.1 g.val.1 h.val.1)
    (funext fun a => Category.assoc (f.val.2 a) (g.val.2 a) (h.val.2 a)))
  inv_comp f := Subtype.ext (Prod.ext (Groupoid.inv_comp f.val.1)
    (funext fun a => Groupoid.inv_comp (f.val.2 a)))
  comp_inv f := Subtype.ext (Prod.ext (Groupoid.comp_inv f.val.1)
    (funext fun a => Groupoid.comp_inv (f.val.2 a)))

/-- All comparison arrows for the diagram groupoid. -/
def arrows (G : Generators V) (J : Catalogue I) (K : Catalogue P)
    (x y : D.Solution R) : Enumeration (x ⟶ y) :=
  (inspect G J x y).solutions (x.pairs y G J K)

/-- Evaluation at a named vertex computes the corresponding theory and state component. -/
def evaluate (D : Diagram L P V) (R : HomRel (Paths V)) (a : V) : D.Solution R ⥤ L.Node where
  obj x := x.node a
  map f := f.val.2 a
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Realization preserves every computed composition and identity in the actual diagram category. -/
noncomputable def native (D : Diagram L P V) (R : HomRel (Paths V)) :
    D.Solution R ⥤ Core (Shape R ⥤ TotalModel.{u}) where
  obj x := ⟨x.diagram⟩
  map f := ⟨realize f⟩
  map_id x := by
    apply Core.hom_ext
    apply NatTrans.ext
    funext a
    exact congrArg Iso.hom (Node.realize_identity (x.node a.as))
  map_comp f g := by
    apply Core.hom_ext
    apply NatTrans.ext
    funext a
    exact congrArg Iso.hom (Node.realize_compose (f.val.2 a.as) (g.val.2 a.as))


end Diagram.Solution

end SHIGURE.FiniteDetermination.Search
