import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationFixedDiagrams
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationConditional

/-! # Every comparison of fixed diagrams (Theorem 23.2)

Both the state and theory components of the fixed equation are tested
at every vertex. The identifications themselves and the restriction of
the ambient comparison are natural on every fixed arrow. Consequently
the comparison lands in the actual diagram completion of Definition 8.11,
with exactly its prescribed type and all of its components.

## Implementation notes

Definition 8.11 compares specified natural isomorphisms. Their equality reduces to
equality on the finite vertex list once the generator equations have been checked.
Comparing just the underlying diagrams would allow automorphisms moving the prescribed
identification.
-/

universe u v w r s t z k l

namespace SHIGURE.FiniteDetermination.Search

open CategoryTheory CategoryTheory.Limits Observation Labeling Presentation ConstrainedChanges

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}
variable {P : Type r} [Groupoid.{s} P] {V : Type t} [Quiver.{z} V]
variable {W : Type k} [Quiver.{l} W]
variable {D : Diagram L P V} {R : HomRel (Paths V)} {K : HomRel (Paths W)}
variable {ι : Shape K ⥤ Shape R}

namespace Diagram.Fixed

variable (F : D.Fixed ι)

/-- Semantic evaluation of the ambient diagram on the given fixed subcategory. -/
noncomputable def restriction (D : Diagram L P V) (ι : Shape K ⥤ Shape R) :
    D.Solution R ⥤ Core (Shape K ⥤ TotalModel.{u}) :=
  Diagram.Solution.native D R ⋙ diagramRestriction ι

namespace Solution

variable {F} (x y : F.Solution)

/-- The fixed comparison condition in the actual two-fiber. -/
def fixed (f : x.raw.ambient ⟶ y.raw.ambient) : Prop :=
  (restriction D ι).map f ≫ y.obj.iso.hom = x.obj.iso.hom

/-- Compute one component of the composite of a restriction and a fixed identification. -/
def composite (f : x.raw.ambient ⟶ y.raw.ambient) (a : W) :
    Node.Arrow (x.raw.ambient.node (atVertex ι a)) (F.values.node a) :=
  Node.compose (f.val.2 (atVertex ι a)) (y.raw.ident a)

/-- The fixed natural transformations agree exactly when every vertex component agrees. -/
theorem fixed_iff (f : x.raw.ambient ⟶ y.raw.ambient) : x.fixed y f ↔
    ∀ a, Node.realize (x.composite y f a) = Node.realize (x.raw.ident a) := by
  constructor
  · intro h a
    rw [composite, Node.realize_compose]
    exact congrArg (fun g => g.iso.app (vertex K a)) h
  · intro h
    apply Core.hom_ext
    apply NatTrans.ext
    funext a
    have ha := h a.as
    rw [composite, Node.realize_compose] at ha
    exact congrArg Iso.hom ha

/-- The equality check at a fixed vertex uses both the input test on interpretation
classes and finite equality of all their actions. -/
def vertexScan (t : TheoryEquality L) (a : W) :
    Scan (fun f => Node.realize (x.composite y f a) = Node.realize (x.raw.ident a)) :=
  let p := fun f => x.composite y f a
  let q := x.raw.ident a
  let th : Scan (fun f => (L.theoryIso (p f).1).hom = (L.theoryIso q.1).hom) :=
    Scan.test .fixedTheory (fun f => t.test (p f).1 q.1) (fun _ => t.correct _ _ _ _)
  let st : Scan (fun f => Node.forward (p f) = Node.forward q) :=
    Scan.test .fixedState (fun f => (D.input x.raw.ambient.raw.tag (atVertex ι a)).same
      (L.input (F.values.node a).index) (Node.forward (p f)) (Node.forward q))
      (fun _ => Inventory.same_iff _ _ _ _)
  (th.both st).iff fun f => (Node.realize_eq_iff (p f) q).symm

/-- The fixed vertices come from the independently specified finite list. -/
def inspect (t : TheoryEquality L) : Scan (x.fixed y) :=
  (Scan.each (P := fun a f =>
    Node.realize (x.composite y f a) = Node.realize (x.raw.ident a))
      F.graph.vertices (x.vertexScan y t)).iff fun f => (x.fixed_iff y f).symm

/-- Exactly the ambient comparisons preserving the chosen identifications. -/
abbrev Comparison := {f : x.raw.ambient ⟶ y.raw.ambient // x.fixed y f}

variable {x y}

/-- Composition, identities and inverses compute on the ambient tables. -/
instance : Groupoid F.Solution where
  Hom := Comparison
  id x := ⟨𝟙 _, by unfold fixed; rw [(restriction D ι).map_id, Category.id_comp]⟩
  comp {x y z} f g := ⟨f.val ≫ g.val, by
    unfold fixed
    rw [(restriction D ι).map_comp, Category.assoc, g.property, f.property]⟩
  inv {x y} f := ⟨Groupoid.inv f.val, by
    unfold fixed
    refine (congrArg ((restriction D ι).map (Groupoid.inv f.val) ≫ ·) f.property.symm).trans ?_
    rw [← Category.assoc, ← (restriction D ι).map_comp, Groupoid.inv_comp,
      (restriction D ι).map_id, Category.id_comp]⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)
  inv_comp f := Subtype.ext (Groupoid.inv_comp f.val)
  comp_inv f := Subtype.ext (Groupoid.comp_inv f.val)

/-- The complete finite list for the actual conditional comparison problem. -/
def arrows (G : Generators V) (J : Catalogue I) (C : Catalogue P) (t : TheoryEquality L)
    (x y : F.Solution) : Enumeration (x ⟶ y) :=
  (x.inspect y t).solutions (Diagram.Solution.arrows G J C x.raw.ambient y.raw.ambient)

/-- Every accepted comparison induces the corresponding actual completion comparison. -/
noncomputable def realize (f : x ⟶ y) : x.obj ⟶ y.obj :=
  endpointFiberHom _ _ ((Diagram.Solution.native D R).map f.val) f.property

/-- All actual arrows between the two fixed diagrams, indexed by the
permitted comparisons of their original types. -/
noncomputable abbrev NativeSquare (x y : F.Solution) :=
  Σ g : x.raw.ambient.raw.tag ⟶ y.raw.ambient.raw.tag, {f : x.obj ⟶ y.obj //
    ∀ a : V, (f.fst.iso.app (vertex R a)).hom.base = (L.theoryIso ((D.index a).map g)).hom}

/-- Recover the global ambient comparison before applying the fixed equation. -/
noncomputable def ambient (q : NativeSquare x y) : x.raw.ambient ⟶ y.raw.ambient :=
  (Diagram.Solution.squareEquiv x.raw.ambient y.raw.ambient).symm
    ⟨q.1, q.2.val.fst.iso, q.2.property⟩

/-- The recovered ambient natural isomorphism is unchanged on every arrow. -/
theorem ambient_eq (q : NativeSquare x y) :
    (Diagram.Solution.native D R).map (ambient q) = q.2.val.fst := by
  let i : Diagram.Solution.NativeSquare x.raw.ambient y.raw.ambient :=
    ⟨q.1,q.2.val.fst.iso,q.2.property⟩
  apply Core.hom_ext
  exact congrArg (fun p => p.2.val.hom)
    ((Diagram.Solution.squareEquiv x.raw.ambient y.raw.ambient).apply_symm_apply i)

/-- Every native comparison satisfies the full fixed test, not just its state equation. -/
noncomputable def recover (q : NativeSquare x y) : x ⟶ y := by
  refine ⟨ambient q, ?_⟩
  unfold fixed restriction
  rw [CategoryTheory.Functor.comp_map, ambient_eq]
  exact endpointFiber_hom_condition _ _ q.2.val

/-- The native Hom with the comparison type specified is recovered in both directions. -/
noncomputable def homEquiv (x y : F.Solution) : (x ⟶ y) ≃ NativeSquare x y where
  toFun f := ⟨f.val.val.1, realize f, (Diagram.Solution.square f.val).2.property⟩
  invFun := recover
  left_inv f := Subtype.ext
    ((Diagram.Solution.squareEquiv x.raw.ambient y.raw.ambient).symm_apply_apply f.val)
  right_inv p := by
    apply congrArg (Sigma.mk p.1)
    apply Subtype.ext
    exact CategoricalPullback.hom_ext (ambient_eq p) (Subsingleton.elim _ _)

/-- The original completion operation on arrows is the one computed on finite tables. -/
noncomputable def native (F : D.Fixed ι) : F.Solution ⥤ DiagramCompletion ι F.diagram where
  obj x := x.obj
  map f := realize f
  map_id x := CategoricalPullback.hom_ext
    ((Diagram.Solution.native D R).map_id x.raw.ambient) (Subsingleton.elim _ _)
  map_comp f g := CategoricalPullback.hom_ext
    ((Diagram.Solution.native D R).map_comp f.val g.val) (Subsingleton.elim _ _)

end Solution
end Diagram.Fixed

end SHIGURE.FiniteDetermination.Search
