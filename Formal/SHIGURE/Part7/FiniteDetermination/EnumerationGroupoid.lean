import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationTheory
import Mathlib.CategoryTheory.Core

/-! # Computing the groupoid of finite endpoints (Theorem 23.2)

## Implementation notes

The allowed comparisons are retained explicitly. To compose two of them,
compose their theory names in the input groupoid and their tagged state
functions in both directions. Turning the resulting function into a
sort-indexed table requires a cast between equal sort names. All information
about semantic isomorphisms is used only in correctness proofs.
-/

universe u v w

namespace SHIGURE.FiniteDetermination.Search

open Observation CategoryTheory

namespace Inventory

variable {S T : Theory.{u}} (d : Inventory S) (e : Inventory T)
variable (i : Interpretation S T) (f : d.Tagged → e.Tagged)

/-- Reindex an actual tagged function on the target sort of the recorded translation. -/
def unpack (h : ∀ x, (f x).1 = i.onSort x.1) : d.State e i :=
  fun s x => cast (congrArg e.frame.carrier (h ⟨s,x⟩)) (f ⟨s,x⟩).2

/-- The sort reindexing does not change the tagged action. -/
theorem unpack_act (h : ∀ x, (f x).1 = i.onSort x.1) :
    d.act e i (d.unpack e i f h) = f := by
  funext x
  exact Sigma.ext (h x).symm (cast_heq _ _)

end Inventory

namespace Labeling

variable {I : Type w} [Groupoid.{v} I] (L : Labeling.{u,v,w} I)

/-- A declared type together with the enumerated model and named assignments. -/
structure Node where
  /-- Its type code. -/
  index : I
  /-- The actual tables and the result of the Law test. -/
  value : (L.input index).Lawful

namespace Node

/-- Enumerate all the lawful states before any constraints on changes or paths. -/
def enumerate (K : Catalogue I) : Enumeration L.Node :=
  recode (sigma K.types fun i => (L.input i).models)
    { toFun := fun a => ⟨a.1,a.2⟩
      invFun := fun a => ⟨a.index,a.value⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {L}

/-- Its original total model. -/
noncomputable def obj (x : L.Node) := (L.input x.index).endpoint x.value

/-- The displayed state values of a node. -/
abbrev States (x : L.Node) := (L.input x.index).Tagged

/-- The actual finite comparison type. Its first projection is never discarded. -/
abbrev Arrow (x y : L.Node) := Σ g : x.index ⟶ y.index, L.Isos g x.value y.value

/-- All allowed comparisons between two fixed nodes. -/
def arrows (K : Catalogue I) (x y : L.Node) : Enumeration (Arrow x y) :=
  sigma (K.comparisons x.index y.index) fun g => L.isos g x.value y.value

variable {x y z : L.Node}

/-- Execute the forward action on states. -/
def forward (f : Arrow x y) : x.States → y.States := L.act f.1 f.2.val.1

/-- Execute the inverse action on states. -/
def backward (f : Arrow x y) : y.States → x.States := L.act (Groupoid.inv f.1) f.2.val.2

/-- The comparison as an isomorphism in the original semantic category. -/
noncomputable def realize (f : Arrow x y) : x.obj ≅ y.obj :=
  (L.realize f.1 x.value y.value f.2).val

/-- The theory name is exactly the base component of the actual comparison. -/
theorem realize_base (f : Arrow x y) : (realize f).hom.base = (L.theoryIso f.1).hom :=
  (L.realize f.1 x.value y.value f.2).property

/-- Its inverse covers the corresponding inverse comparison in the catalogue. -/
theorem realize_inv_base (f : Arrow x y) :
    (realize f).inv.base = (L.theoryIso (Groupoid.inv f.1)).hom :=
  L.inv_base f.1 x.value y.value (L.realize f.1 x.value y.value f.2)

/-- Equality can be checked on the type component and the entire state function. -/
theorem ext {f g : Arrow x y} (tag : f.1 = g.1) (h : forward f = forward g) : f = g := by
  rcases f with ⟨i, f⟩
  rcases g with ⟨j, g⟩
  change i = j at tag
  subst j
  apply congrArg (Sigma.mk i)
  apply (L.isoEquiv i x.value y.value).injective
  apply Subtype.ext
  apply Iso.ext
  exact Total.ext ((L.realize i x.value y.value f).property.trans
    (L.realize i x.value y.value g).property.symm) h

/-- A comparison candidate can be checked for equality without inspecting any proof. -/
def equal (K : Catalogue I) (f g : Arrow x y) : Bool :=
  @decide _ (K.equal _ _ f.1 g.1) &&
    (L.input x.index).same (L.input y.index) (forward f) (forward g)

/-- This is the full equality test, even when two different types act identically. -/
theorem equal_iff (K : Catalogue I) (f g : Arrow x y) : equal K f g = true ↔ f = g := by
  letI := K.equal x.index y.index
  rw [equal, Bool.and_eq_true, decide_eq_true_iff, Inventory.same_iff]
  exact ⟨fun h => ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- Compare actual endpoint isomorphisms when different tags can have
the same projection at this endpoint. The test uses the specified decision
procedure for equality of the represented theory interpretations. -/
def sameRealization (theoryEq : ∀ {i j : I}, (i ⟶ j) → (i ⟶ j) → Bool)
    (f g : Arrow x y) : Bool :=
  theoryEq f.1 g.1 && (L.input x.index).same (L.input y.index) (forward f) (forward g)

/-- Equality after realization detects precisely the interpretation class and the
action on every state, independently of the supplied decision procedures. -/
theorem realize_eq_iff (f g : Arrow x y) :
    realize f = realize g ↔
      (L.theoryIso f.1).hom = (L.theoryIso g.1).hom ∧ forward f = forward g := by
  constructor
  · intro he
    have e := (Total.eq_iff _ _).mp (congrArg Iso.hom he)
    exact ⟨(realize_base f).symm.trans (e.1.trans (realize_base g)), e.2⟩
  · rintro ⟨hbase, hact⟩
    exact Iso.ext (Total.ext ((realize_base f).trans (hbase.trans (realize_base g).symm)) hact)

/-- Equality of the underlying isomorphisms, even for redundant comparison tags. -/
theorem sameRealization_iff (theoryEq : ∀ {i j : I}, (i ⟶ j) → (i ⟶ j) → Bool)
    (h : ∀ i j (a b : i ⟶ j),
      theoryEq a b = true ↔ (L.theoryIso a).hom = (L.theoryIso b).hom)
    (f g : Arrow x y) : sameRealization theoryEq f g = true ↔ realize f = realize g := by
  rw [sameRealization, Bool.and_eq_true, h, Inventory.same_iff, realize_eq_iff]

/-- If this node type lists actual isomorphisms without duplicate names,
the native comparison retains the whole finite code. -/
theorem realize_injective
    (faithful : Function.Injective (fun g : x.index ⟶ y.index => (L.theoryIso g).hom)) :
    Function.Injective (realize : Arrow x y → (x.obj ≅ y.obj)) := by
  intro f g h
  apply ext
  · apply faithful
    exact (realize_base f).symm.trans ((congrArg (fun p => p.hom.base) h).trans (realize_base g))
  · exact congrArg (fun p => Total.action p.hom) h

/-- With faithful type names the executable equality test decides equality
of the underlying total isomorphisms as well. -/
theorem equal_iff_realize (K : Catalogue I) (f g : Arrow x y)
    (faithful : Function.Injective (fun g : x.index ⟶ y.index => (L.theoryIso g).hom)) :
    equal K f g = true ↔ realize f = realize g :=
  (equal_iff K f g).trans (realize_injective faithful).eq_iff.symm

/-- Native realization with the comparison type fixed retains all isomorphisms of that type. -/
noncomputable def allEquiv (x y : L.Node) :
    Arrow x y ≃ Σ g : x.index ⟶ y.index, L.NativeIsos g x.value y.value :=
  Equiv.sigmaCongrRight fun g => L.isoEquiv g x.value y.value

/-- Reindex two computed tagged actions whose semantic meaning is known from the laws.
The proof argument does not supply any data to the computed table. -/
def pack (g : x.index ⟶ y.index) (f : x.States → y.States) (r : y.States → x.States)
    (ok : ∃ q : L.NativeIsos g x.value y.value,
      f = Total.action q.val.hom ∧ r = Total.action q.val.inv) : Arrow x y := by
  have hf : ∀ a, (f a).1 = (L.word g).onSort a.1 := by
    obtain ⟨q, eq, _⟩ := ok
    intro a
    rw [eq]
    change Theory.sortMap q.val.hom.base a.1 = _
    rw [q.property]
    rfl
  have hr : ∀ a, (r a).1 = (L.word (Groupoid.inv g)).onSort a.1 := by
    obtain ⟨q, _, eq⟩ := ok
    intro a
    rw [eq]
    change Theory.sortMap q.val.inv.base a.1 = _
    rw [L.inv_base g x.value y.value q]
    rfl
  let p : L.Pair g :=
    ((L.input x.index).unpack (L.input y.index) (L.word g) f hf,
     (L.input y.index).unpack (L.input x.index) (L.word (Groupoid.inv g)) r hr)
  refine ⟨g, p, ((L.isoScan g x.value y.value).correct p).mp ?_⟩
  obtain ⟨q, eq, er⟩ := ok
  exact L.passes_of_actions g x.value y.value p q
    (((L.input x.index).unpack_act _ _ _ hf).trans eq)
    (((L.input y.index).unpack_act _ _ _ hr).trans er)

/-- Readback of the forward computation. -/
theorem forward_pack (g : x.index ⟶ y.index) (f r ok) :
    forward (pack (x := x) (y := y) g f r ok) = f :=
  by
    apply Inventory.unpack_act
    change ∀ a, (f a).1 = (L.word g).onSort a.1
    obtain ⟨q,eq,_⟩ := ok
    intro a
    rw [eq]
    change Theory.sortMap q.val.hom.base a.1 = _
    rw [q.property]
    rfl

/-- Readback of the reverse computation. -/
theorem backward_pack (g : x.index ⟶ y.index) (f r ok) :
    backward (pack (x := x) (y := y) g f r ok) = r :=
  by
    apply Inventory.unpack_act
    change ∀ a, (r a).1 = (L.word (Groupoid.inv g)).onSort a.1
    obtain ⟨q,_,eq⟩ := ok
    intro a
    rw [eq]
    change Theory.sortMap q.val.inv.base a.1 = _
    rw [L.inv_base g x.value y.value q]
    rfl

/-- Compute the identity comparison from the groupoid identity and two identity functions. -/
def identity (x : L.Node) : Arrow x x :=
  pack (𝟙 x.index) id id
    ⟨⟨Iso.refl x.obj, (L.word_id x.index).symm⟩,
      (Total.action_id x.obj).symm, (Total.action_id x.obj).symm⟩

/-- Compose the theory comparisons and the two pairs of functions, in their respective orders. -/
def compose (f : Arrow x y) (g : Arrow y z) : Arrow x z :=
  pack (f.1 ≫ g.1) (forward g ∘ forward f) (backward f ∘ backward g) (by
    refine ⟨⟨realize f ≪≫ realize g, ?_⟩,
      (Total.action_comp (realize f).hom (realize g).hom).symm,
      (Total.action_comp (realize g).inv (realize f).inv).symm⟩
    change (realize f).hom.base ≫ (realize g).hom.base = (L.theoryIso _).hom
    rw [realize_base, realize_base]
    exact (L.word_comp f.1 g.1).symm)

/-- Reverse a comparison by swapping its recorded functions. -/
def reverse (f : Arrow x y) : Arrow y x :=
  pack (Groupoid.inv f.1) (backward f) (forward f)
    ⟨⟨(realize f).symm, realize_inv_base f⟩, rfl, rfl⟩

/-- The computed composition uses precisely the composite state function. -/
theorem forward_compose (f : Arrow x y) (g : Arrow y z) :
    forward (compose f g) = forward g ∘ forward f := by
  unfold compose
  apply forward_pack

/-- The computed identity acts by identity. -/
theorem forward_identity (x : L.Node) : forward (identity x) = id := by
  unfold identity
  apply forward_pack

/-- The computed inverse acts by the recorded reverse table. -/
theorem forward_reverse (f : Arrow x y) : forward (reverse f) = backward f := by
  unfold reverse
  apply forward_pack

/-- These executable operations satisfy all groupoid laws. -/
instance : Groupoid L.Node where
  Hom := Arrow
  id := identity
  comp := compose
  inv := reverse
  id_comp f := ext (Category.id_comp f.1) (by rw [forward_compose, forward_identity]; rfl)
  comp_id f := ext (Category.comp_id f.1) (by rw [forward_compose, forward_identity]; rfl)
  assoc f g h := ext (Category.assoc f.1 g.1 h.1) (by simp only [forward_compose]; rfl)
  inv_comp f := ext (Groupoid.inv_comp f.1)
    (by rw [forward_compose, forward_reverse, forward_identity]; exact funext f.2.property.2.2.2)
  comp_inv f := ext (Groupoid.comp_inv f.1)
    (by rw [forward_compose, forward_reverse, forward_identity]; exact funext f.2.property.2.2.1)

/-- Semantic readback sends the computed identity to the actual identity isomorphism. -/
theorem realize_identity (x : L.Node) : realize (identity x) = Iso.refl x.obj := by
  apply Iso.ext
  apply Total.ext
  · exact (realize_base (identity x)).trans (L.word_id x.index)
  · exact (forward_identity x).trans (Total.action_id x.obj).symm

/-- Semantic readback sends the computed composite to the actual composite. -/
theorem realize_compose (f : Arrow x y) (g : Arrow y z) :
    realize (compose f g) = realize f ≪≫ realize g := by
  apply Iso.ext
  apply Total.ext
  · change _ = (realize f).hom.base ≫ (realize g).hom.base
    rw [realize_base, realize_base, realize_base]
    exact L.word_comp f.1 g.1
  · exact (forward_compose f g).trans (Total.action_comp (realize f).hom (realize g).hom).symm

/-- The inverse computed by exchanging the two state maps is the actual inverse. -/
theorem realize_reverse (f : Arrow x y) : realize (reverse f) = (realize f).symm := by
  apply Iso.ext
  apply Total.ext
  · exact (realize_base (reverse f)).trans (realize_inv_base f).symm
  · exact forward_reverse f

/-- The native endpoint groupoid comparison, over the given catalogue of allowed types. -/
noncomputable def native (L : Labeling.{u,v,w} I) : L.Node ⥤ Core TotalModel.{u} where
  obj x := ⟨x.obj⟩
  map f := ⟨realize f⟩
  map_id x := Core.hom_ext (congrArg Iso.hom (realize_identity x))
  map_comp f g := Core.hom_ext (congrArg Iso.hom (realize_compose f g))

end Node
end Labeling

end SHIGURE.FiniteDetermination.Search
