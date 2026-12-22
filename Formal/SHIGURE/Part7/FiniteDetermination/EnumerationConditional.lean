import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationGroupoid
import Formal.SHIGURE.Part3.ConstrainedChanges.CategoricalPullback

/-! # Conditional changes over a fixed endpoint (Theorem 23.2)

The endpoint functor may be either of the two computed projections.
A chosen identification is part of the output. Its theory comparison
and the action on every tagged state are tested independently. The
readback is into the actual two-fiber of Construction 8.8.

## Implementation notes

Use a functor to the enumerated node groupoid to implement both endpoint choices in
Construction 8.8. Testing equality of the endpoints themselves would miss isomorphic
representatives and testing only their state functions could hide a change of sort.
-/

universe u v w r s

namespace SHIGURE.FiniteDetermination.Search

open CategoryTheory CategoryTheory.Limits Observation Labeling ConstrainedChanges

variable {I : Type w} [Groupoid.{v} I] (L : Labeling.{u,v,w} I)

/-- The specified equality test for the permitted theory comparisons.
Different names can represent the same interpretation. -/
structure TheoryEquality where
  /-- Decide equality of the two interpretations at the selected position. -/
  test : ∀ {i j : I}, (i ⟶ j) → (i ⟶ j) → Bool
  /-- Correctness is in the actual quotient category of theories. -/
  correct : ∀ i j (f g : i ⟶ j),
    test f g = true ↔ (L.theoryIso f).hom = (L.theoryIso g).hom

variable {L} {E : Type r} [Groupoid.{s} E] (D : E ⥤ L.Node) (a : L.Node)

/-- One unrestricted change, together with an allowed identification of its evaluated endpoint.
Additional conditions on this pair can be applied by the same record filters. -/
structure Conditional where
  /-- The complete change record. -/
  step : E
  /-- Its endpoint comparison, including the type component. -/
  ident : Node.Arrow (D.obj step) a

namespace Conditional

/-- First enumerate changes, then all permitted type comparisons and all their bijections. -/
def enumerate (K : Catalogue I) (e : Enumeration E) : Enumeration (Conditional D a) :=
  recode (sigma e fun x => Node.arrows K (D.obj x) a)
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.step, x.ident⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Every allowed actual identification is represented, with its prescribed comparison name. -/
noncomputable def allEquiv :
    Conditional D a ≃ Σ x : E, Σ g : (D.obj x).index ⟶ a.index,
      L.NativeIsos g (D.obj x).value a.value :=
  (show Conditional D a ≃ Σ x : E, Node.Arrow (D.obj x) a from
    { toFun := fun x => ⟨x.step,x.ident⟩
      invFun := fun x => ⟨x.1,x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans
    (Equiv.sigmaCongrRight fun x => Node.allEquiv (D.obj x) a)

variable {D a}

/-- The computed composite appearing on the left of the fixed endpoint equation. -/
def composite (x y : Conditional D a) (f : x.step ⟶ y.step) :
    Node.Arrow (D.obj x.step) a :=
  Node.compose (D.map f) y.ident

/-- Construction 8.8 interpreted in the actual total model category. -/
noncomputable def obj (x : Conditional D a) :
    EndpointFiber (D ⋙ Node.native L) (Core.mk a.obj) :=
  endpointFiberObj _ _ x.step (Core.isoMk (Node.realize x.ident))

/-- An actual object belongs to the specified finite type range exactly when
the theory component of its fixed identification has a permitted name. -/
theorem image_iff (z : EndpointFiber (D ⋙ Node.native L) (Core.mk a.obj)) :
    (∃ x : Conditional D a, x.obj = z) ↔
    ∃ g : (D.obj z.fst).index ⟶ a.index, z.iso.hom.iso.hom.base = (L.theoryIso g).hom := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.ident.1, Node.realize_base x.ident⟩
  · rcases z with ⟨z,⟨⟨⟩⟩,i⟩
    rintro ⟨g,hg⟩
    let q : L.NativeIsos g (D.obj z).value a.value := ⟨i.hom.iso,hg⟩
    let x : Conditional D a := ⟨z,g,(L.isoEquiv g _ _).symm q⟩
    have hi : Core.isoMk (x := (D ⋙ Node.native L).obj z) (y := Core.mk a.obj)
        (Node.realize x.ident) = i := by
      apply Iso.ext
      apply Core.hom_ext
      exact congrArg (fun h => h.val.hom) ((L.isoEquiv g _ _).apply_symm_apply q)
    exact ⟨x, congrArg (endpointFiberObj _ _ z) hi⟩

variable (x y : Conditional D a)

/-- The original equation in the semantic model groupoid, with no forgotten components. -/
def fixed (f : x.step ⟶ y.step) : Prop :=
  (D ⋙ Node.native L).map f ≫ y.obj.iso.hom = x.obj.iso.hom

/-- Reassemble the semantic comparison before testing the fixed equality. -/
theorem fixed_iff (f : x.step ⟶ y.step) :
    x.fixed y f ↔ Node.realize (x.composite y f) = Node.realize x.ident := by
  rw [composite, Node.realize_compose]
  exact ⟨fun h => congrArg (fun g => g.iso) h, fun h => Core.hom_ext (congrArg Iso.hom h)⟩

/-- Test the theory equation and the state equation, even when the two
compared interpretations have different representatives. -/
def inspect (t : TheoryEquality L) : Scan (x.fixed y) :=
  let f := x.composite y
  let th : Scan (fun g => (L.theoryIso (f g).1).hom = (L.theoryIso x.ident.1).hom) :=
    Scan.test .fixedTheory (fun g => t.test (f g).1 x.ident.1) (fun _ => t.correct _ _ _ _)
  let st : Scan (fun g => Node.forward (f g) = Node.forward x.ident) :=
    Scan.test .fixedState (fun g => (L.input (D.obj x.step).index).same (L.input a.index)
      (Node.forward (f g)) (Node.forward x.ident)) (fun _ => Inventory.same_iff _ _ _ _)
  (th.both st).iff fun g =>
    (Node.realize_eq_iff (f g) x.ident).symm.trans (x.fixed_iff y g).symm

/-- The remaining comparisons between two fixed records. -/
abbrev Comparison := {f : x.step ⟶ y.step // x.fixed y f}

variable {x y}

/-- Closure of the fixed condition is proved in the actual semantic category. -/
instance : Groupoid (Conditional D a) where
  Hom := Comparison
  id x := ⟨𝟙 _, by unfold fixed; rw [CategoryTheory.Functor.map_id, Category.id_comp]⟩
  comp {x y z} f g := ⟨f.val ≫ g.val, by
    unfold fixed
    rw [CategoryTheory.Functor.map_comp, Category.assoc, g.property, f.property]⟩
  inv {x y} f := ⟨Groupoid.inv f.val, by
    unfold fixed
    refine (congrArg ((D ⋙ Node.native L).map (Groupoid.inv f.val) ≫ ·) f.property.symm).trans ?_
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, Groupoid.inv_comp,
      CategoryTheory.Functor.map_id, Category.id_comp]⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)
  inv_comp f := Subtype.ext (Groupoid.inv_comp f.val)
  comp_inv f := Subtype.ext (Groupoid.comp_inv f.val)

/-- Exhaust all input comparisons and apply the two fixed tests. -/
def arrows (t : TheoryEquality L) (e : ∀ a b : E, Enumeration (a ⟶ b))
    (x y : Conditional D a) : Enumeration (x ⟶ y) :=
  (x.inspect y t).solutions (e x.step y.step)

/-- An exact comparison of the computed Hom with all the arrows of the two-fiber. -/
noncomputable def homEquiv (x y : Conditional D a) : (x ⟶ y) ≃ (x.obj ⟶ y.obj) where
  toFun f := endpointFiberHom _ _ f.val f.property
  invFun f := ⟨f.fst, endpointFiber_hom_condition _ _ f⟩
  left_inv _ := rfl
  right_inv _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)

/-- All three groupoid operations on the computed fixed fiber are the semantic ones. -/
noncomputable def native (D : E ⥤ L.Node) (a : L.Node) :
    Conditional D a ⥤ EndpointFiber (D ⋙ Node.native L) (Core.mk a.obj) where
  obj x := x.obj
  map {x y} f := x.homEquiv y f
  map_id _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
  map_comp _ _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)

/-- The printed tables can also be projected to the original record and comparison. -/
def underlying (D : E ⥤ L.Node) (a : L.Node) : Conditional D a ⥤ E where
  obj x := x.step
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl


end Conditional

end SHIGURE.FiniteDetermination.Search
