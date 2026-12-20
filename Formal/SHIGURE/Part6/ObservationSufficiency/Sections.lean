import Formal.SHIGURE.Part6.ObservationSufficiency.Readouts
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.CategoryTheory.Groupoid.Discrete

/-! # Sections of states and observations

Construction 20.1 and Proposition 20.2. Each object of the input category
specifies its actual Part I structure. In a groupoid the maps below are
isomorphism transports. Allowing more general arrows also handles the
forward comparisons used in a change of coefficients.

## Implementation notes

We use mathlib's `Functor.sections`, with the carrier functor varying over
the family. Replacing carriers by one fixed codomain would identify values
which need to be transported first. Multiple inputs use `Assignment`,
the Part I finite dependent product including the empty context.
-/

open CategoryTheory
universe u v w t
namespace SHIGURE.Query

variable {σ : Signature.{u}} {U : Type v} [Category.{w} U]
  (A : U ⥤ Structure σ)

/-- The state family of Construction 20.1 at a named sort. -/
@[simps]
def states (s : σ.SortType) : U ⥤ Type u where
  obj x := (A.obj x).carrier s
  map f := (show StructureMap _ _ from A.map f).onSort s
  map_id x := by rw [A.map_id]; rfl
  map_comp f g := by rw [A.map_comp]; rfl

/-- The given input is in the actual graph domain and is stable under
every map of the family. -/
noncomputable def wordValue {s t : σ.SortType} (p : OperationWord σ s t)
    (x : (states A s).sections) (h : ∀ i, x.val i ∈ p.domain (A.obj i)) :
    (states A t).sections :=
  ⟨fun i => ((p.eval (A.obj i) (x.val i)).get (h i)), by
    intro i j f
    let φ : StructureMap (A.obj i) (A.obj j) := A.map f
    have eq : φ.onSort s (x.val i) = x.val j := x.property f
    have hy := p.evaluates_map φ (p.evaluates_get _ _ (h i))
    rw [eq] at hy
    exact Part.mem_unique ((p.mem_eval_iff _ _ _).mpr hy) ⟨_, rfl⟩⟩

/-- The transported word section retains the value on its graph domain. -/
theorem wordValue_mem {s t : σ.SortType} (p : OperationWord σ s t)
    (x : (states A s).sections) (h : ∀ i, x.val i ∈ p.domain (A.obj i)) (i : U) :
    (wordValue A p x h).val i ∈ p.eval (A.obj i) (x.val i) := ⟨_, rfl⟩

/-- Theorem 1.8(2) evaluates a selected term on a natural tuple of
inputs. This also handles a designated quantity with its own domain. -/
noncomputable def termValue {Γ : List σ.SortType} {s : σ.SortType}
    (p : Term σ Γ s) (x : ∀ i, p.domain (A.obj i))
    (hx : ∀ {i j} (f : i ⟶ j), (x i).val.map
      (show StructureMap _ _ from A.map f).onSort = (x j).val) :
    (states A s).sections :=
  ⟨fun i => (p.eval (A.obj i) (x i).val).get ((p.mem_domain_iff _ _).mp (x i).property),
    by
      intro i j f
      let φ : StructureMap (A.obj i) (A.obj j) := A.map f
      have h := φ.evaluates_map p _ _
        ((p.mem_eval_iff _ _ _).mp (show (p.eval (A.obj i) (x i).val).get
          ((p.mem_domain_iff _ _).mp (x i).property) ∈ p.eval (A.obj i) (x i).val from ⟨_, rfl⟩))
      have e : (x i).val.map φ.onSort = (x j).val := hx f
      rw [e] at h
      exact Part.mem_unique ((p.mem_eval_iff _ _ _).mpr h) ⟨_, rfl⟩⟩

/-- Section API for a designated quantity in Proposition 20.2. -/
theorem termValue_mem {Γ : List σ.SortType} {s : σ.SortType}
    (p : Term σ Γ s) (x : ∀ i, p.domain (A.obj i)) (hx) (i : U) :
    (termValue A p x hx).val i ∈ p.eval (A.obj i) (x i).val := ⟨_, rfl⟩

variable {A} {O : Type t}

/-- Read a transported value with a fixed-codomain invariant readout. -/
def readSection {Y : U ⥤ Type u} (v : Y.sections) (r : ∀ i, Y.obj i → O)
    (comm : ∀ {i j} (f : i ⟶ j) (y), r j (Y.map f y) = r i y) :
    ((Functor.const U).obj O).sections :=
  ⟨fun i => r i (v.val i), fun {i j} f =>
    (comm f (v.val i)).symm.trans (congrArg (r j) (v.property f))⟩

/-- Evaluate the fixed reading in its own value sort. -/
@[simp]
theorem readSection_apply {Y : U ⥤ Type u} (v : Y.sections) (r : ∀ i, Y.obj i → O)
    (comm) (i : U) : (readSection v r comm).val i = r i (v.val i) := rfl

/-- Apply the commuting terminal observation to the specified word. -/
noncomputable def wordQuery {s t : σ.SortType} (p : OperationWord σ s t)
    (x : (states A s).sections) (h : ∀ i, x.val i ∈ p.domain (A.obj i))
    (o : ∀ i, (A.obj i).carrier t → O)
    (comm : ∀ {i j} (f : i ⟶ j) y, o j ((states A t).map f y) = o i y) :
    ((Functor.const U).obj O).sections :=
  readSection (wordValue A p x h) o comm

/-- Equation (20.1) is evaluated on precisely the selected state. -/
theorem wordQuery_apply {s t : σ.SortType} (p : OperationWord σ s t)
    (x : (states A s).sections) (h : ∀ i, x.val i ∈ p.domain (A.obj i))
    (o : ∀ i, (A.obj i).carrier t → O) (comm) (i : U) :
    (wordQuery p x h o comm).val i = readWord p (A.obj i) (o i) ⟨x.val i, h i⟩ := rfl

/-- Proposition 20.2 for the family of permitted marks. The image of a
mark must be allowed, and the reading is constant on each nonempty fiber. -/
noncomputable def forgetMarks (M : U ⥤ Type u)
    (q : ∀ i, M.obj i → O) (comm : ∀ {i j} (f : i ⟶ j) x, q j (M.map f x) = q i x)
    (inh : ∀ i, Nonempty (M.obj i)) (same : ∀ i x y, q i x = q i y) :
    ((Functor.const U).obj O).sections := by
  have h := fun i => (unmarked_iff (q i)).mpr ⟨inh i, same i⟩
  exact ⟨fun i => (h i).choose, fun {i j} f =>
    ((h i).choose_spec.1.map (h j).choose_spec.1 (M.map f) id (comm f)).symm⟩

/-- Every permitted mark returns the component of the forgotten query. -/
theorem forgetMarks_apply (M : U ⥤ Type u) (q : ∀ i, M.obj i → O) (comm inh same)
    (i : U) (x : M.obj i) : q i x = (forgetMarks M q comm inh same).val i :=
  ((unmarked_iff (q i)).mpr ⟨inh i, same i⟩).choose_spec.1.2 x

/-- Product of word, Law, and unmarked components, without any size
restriction on the index of observations. -/
def bundle {J : Type*} {Z : J → Type t} (q : ∀ j, ((Functor.const U).obj (Z j)).sections) :
    ((Functor.const U).obj (∀ j, Z j)).sections :=
  ⟨fun x j => (q j).val x, fun f => funext fun j => (q j).property f⟩

/-- Each product coordinate is evaluated at the same input. -/
@[simp]
theorem bundle_apply {J : Type*} {Z : J → Type t}
    (q : ∀ j, ((Functor.const U).obj (Z j)).sections) (i : U) (j : J) :
    (bundle q).val i j = (q j).val i := rfl

/-- Proposition 20.2 with the entire value product as discrete target. -/
@[simps]
def observation (q : ((Functor.const U).obj O).sections) : U ⥤ Discrete O where
  obj x := ⟨q.val x⟩
  map f := Discrete.eqToHom' (q.property f)

/-- Proposition 20.2 with only the realizable readings as discrete target. -/
@[simps]
def observationImage (q : ((Functor.const U).obj O).sections) :
    U ⥤ Discrete (Set.range q.val) where
  obj x := ⟨Set.rangeFactorization q.val x⟩
  map f := Discrete.eqToHom' (Subtype.ext (q.property f))

/-- The image-valued observation reaches every object of its codomain. -/
theorem observationImage_surjective (q : ((Functor.const U).obj O).sections) :
    Function.Surjective (observationImage q).obj := by
  rintro ⟨b, x, rfl⟩
  exact ⟨x, rfl⟩

end SHIGURE.Query
