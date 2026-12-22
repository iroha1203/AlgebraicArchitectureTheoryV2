import Formal.SHIGURE.Part7.LocalReconstruction.CoverageEntries
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRecords
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeEvaluations

/-! # Joining observations of an admissibility and evaluation problem

Use the very same coverage condition for independent membership records,
for comparison tests on every arrow, and for the entire evaluation graph
and its allowed values. Primitive consistency gives the two kinds of
tables used by Theorem 22.5. Splitting the entries of either table and
joining them again recovers it exactly.

## Implementation notes

The two independent conditions of Setting 22.4 require reports on every raw candidate
and all available arrows. Recording only the successful part of the evaluation graph
would omit excluded values and could turn a partial evaluation into an apparently
total map.
-/

noncomputable section

universe u v i j e

namespace SHIGURE.Reconstruction.Coverage

open CategoryTheory Relative

variable {X : Type u} [Category.{v} X] {I : Type i} {J : Type j}

/-- On a covered proposition table, truth at a slot is the occurrence of its positive report. -/
private theorem positive {K : Type u} {D : Reports I (fun _ : K => Prop)}
    (h : Cover D) (k : K) : h.tables.value k ↔ Seen D k True := by
  rw [h.seen_iff k trivial]
  exact ⟨fun e => propext (iff_true_intro e),fun e => Eq.mpr e trivial⟩

/-- The candidate and comparison reports have separate sources. -/
structure Tests (I : Type i) (J : Type j) (X : Type u) [Category.{v} X] where
  objects : Reports I (fun _ : X => Prop)
  arrows : ∀ x y : X, Reports J (fun _ : x ⟶ y => Prop)

namespace Tests

variable [IsGroupoid X] (t : Tests I J X)

/-- These tests are imposed on the joined entries themselves. -/
structure Valid : Prop where
  objects : Cover t.objects
  arrows : ∀ x y, Cover (t.arrows x y)
  refl : ∀ {x}, Seen t.objects x True → Seen (t.arrows x x) (𝟙 x) True
  trans : ∀ {x y z}, Seen t.objects x True → Seen t.objects y True → Seen t.objects z True →
    ∀ (f : x ⟶ y) (g : y ⟶ z), Seen (t.arrows x y) f True →
      Seen (t.arrows y z) g True → Seen (t.arrows x z) (f ≫ g) True
  symm : ∀ {x y}, Seen t.objects x True → Seen t.objects y True →
    ∀ f : x ⟶ y, Seen (t.arrows x y) f True → Seen (t.arrows y x) (inv f) True

variable {t}

/-- No image condition is imposed on candidates. Only the independent
object and arrow tests from the reports are used. -/
def Valid.criteria (h : t.Valid) : Criteria X where
  objects := h.objects.tables
  arrows x y := (h.arrows x y).tables
  refl {x} hx := (positive (h.arrows x x) _).mpr (h.refl ((positive h.objects x).mp hx))
  trans {x y z} hx hy hz f g hf hg :=
    (positive (h.arrows x z) _).mpr (h.trans ((positive h.objects x).mp hx)
      ((positive h.objects y).mp hy) ((positive h.objects z).mp hz) f g
      ((positive (h.arrows x y) f).mp hf) ((positive (h.arrows y z) g).mp hg))
  symm {x y} hx hy f hf := (positive (h.arrows y x) _).mpr
    (h.symm ((positive h.objects x).mp hx) ((positive h.objects y).mp hy) f
      ((positive (h.arrows x y) f).mp hf))

/-- Membership of an admitted object reads exactly its joined positive bit. -/
theorem Valid.admitted (h : t.Valid) (x : X) :
    h.criteria.objects.value x ↔ Seen t.objects x True := positive h.objects x

/-- Membership of an arrow in the comparison criterion is determined by its reports. -/
theorem Valid.comparison (h : t.Valid) {x y : X} (f : x ⟶ y) :
    (h.criteria.arrows x y).value f ↔ Seen (t.arrows x y) f True := positive (h.arrows x y) f

/-- Resolve parallel and nonparallel arrows at distinct source labels. -/
def split (C : Criteria X) : Tests X (Σ x y : X, x ⟶ y) X where
  objects := Cover.singletons C.objects.value
  arrows x y i f p := i = ⟨x,y,f⟩ ∧ (C.arrows x y).value f = p

/-- Splitting both parts of a criterion preserves its three closure laws. -/
theorem split_valid (C : Criteria X) : (split C).Valid := by
  have obj (x : X) : Seen (split C).objects x True ↔ C.objects.value x := by
    change Seen (Cover.singletons C.objects.value) x True ↔ _
    rw [← positive (Cover.singleton_cover C.objects.value),Cover.singleton_tables]
  have arr {x y : X} (f : x ⟶ y) :
      Seen ((split C).arrows x y) f True ↔ (C.arrows x y).value f := by
    change (∃ i, i = (⟨x,y,f⟩ : Σ x y : X, x ⟶ y) ∧ (C.arrows x y).value f = True) ↔ _
    simp
  exact {
    objects := Cover.singleton_cover C.objects.value
    arrows := fun x y =>
      ⟨fun f _ => ⟨_,⟨x,y,f⟩,rfl,rfl⟩,fun _ _ _ _ _ h k => h.2.symm.trans k.2⟩
    refl := fun h => (arr _).mpr (C.refl ((obj _).mp h))
    trans := fun a b c f g h k => (arr _).mpr
      (C.trans ((obj _).mp a) ((obj _).mp b) ((obj _).mp c) f g ((arr _).mp h) ((arr _).mp k))
    symm := fun a b f h =>
      (arr _).mpr (C.symm ((obj _).mp a) ((obj _).mp b) f ((arr _).mp h)) }

/-- Joining the individual reports of a criterion gives that same criterion. -/
theorem roundtrip (C : Criteria X) : (split_valid C).criteria = C := by
  have ext : ∀ a b : Criteria X, a.objects = b.objects → a.arrows = b.arrows → a = b := by
    rintro ⟨a,b,_⟩ ⟨d,e,_⟩ rfl rfl
    rfl
  apply ext
  · exact Cover.singleton_tables _
  · funext x y
    exact (((split_valid C).arrows x y).unique _).mpr (fun _ _ _ h => h.2) |>.symm

end Tests

/-- The value graph before membership is checked and the separate V bits. -/
structure Values (I : Type i) (J : Type j) (X : Type u) (E : Type e) where
  graph : Reports I (fun _ : GraphSlot (fun _ : Unit => X) (fun _ => E) => Prop)
  membership : Reports J (fun _ : E => Prop)

namespace Values

variable {E : Type e} (a : Values I J X E)

/-- A proposed output occurs when its graph slot has a positive report. -/
def At (x : X) (y : E) : Prop := Seen a.graph ⟨(),x,y⟩ True

/-- No restriction to feasible solutions is made when testing totality
and invariance of the observation map. -/
structure Valid : Prop where
  graph : Cover a.graph
  membership : Cover a.membership
  total : GraphPresentation.IsTotal a.At
  invariant : ∀ {x y : X}, (x ⟶ y) → ∀ e, a.At x e → a.At y e

variable {a}

/-- Totality and functionality of the joined graph yield the evaluation map table. -/
def Valid.map (h : a.Valid) : MapTable (fun _ : Unit => X) (fun _ => E) where
  tables := h.graph.tables
  total i := by
    cases i
    have e : (fun x y => h.graph.tables.value ⟨(),x,y⟩) = a.At :=
      funext fun _ => funext fun _ => propext (positive h.graph _)
    rw [e]
    exact h.total

/-- A reported value is exactly the output recovered from the joined graph. -/
theorem Valid.graph_iff (h : a.Valid) (x : X) (e : E) :
    a.At x e ↔ h.map.apply () x = e :=
  (positive h.graph _).symm.trans (h.map.graph_iff () x e)

/-- Use the independent graph and subset reports to form the input of Equation (22.5). -/
def Valid.tables (h : a.Valid) : EvaluationTables X E where
  graph := h.map
  membership := h.membership.tables
  invariant {x y} f :=
    ((h.graph_iff y _).mp (h.invariant f _ ((h.graph_iff x _).mpr rfl))).symm

/-- The allowed subset is read directly from the joined membership bits. -/
theorem Valid.allowed (h : a.Valid) (e : E) :
    e ∈ h.tables.allowed ↔ Seen a.membership e True := positive h.membership e

/-- Split a marked evaluation and its allowed subset into two families of singleton reports. -/
def split (t : EvaluationTables X E) :
    Values (GraphSlot (fun _ : Unit => X) (fun _ => E)) E X E :=
  ⟨Cover.singletons t.graph.tables.value,Cover.singletons t.membership.value⟩

/-- The specified invariant evaluation gives complete and consistent graph and membership
reports. -/
theorem split_valid (t : EvaluationTables X E) : (split t).Valid := by
  have e : (split t).At = t.graph.graph () := by
    funext x y
    apply propext
    unfold At split
    rw [← positive (Cover.singleton_cover t.graph.tables.value),Cover.singleton_tables]
    rfl
  refine ⟨Cover.singleton_cover _,Cover.singleton_cover _,e.symm ▸ t.graph.total (),?_⟩
  intro x y f b
  rw [e,t.graph.graph_iff,t.graph.graph_iff,t.invariant f]
  exact id

/-- The original evaluation and every allowed-value bit survive splitting and joining. -/
theorem roundtrip (t : EvaluationTables X E) : (split_valid t).tables = t := by
  have ext : ∀ a b : EvaluationTables X E, a.graph.tables = b.graph.tables →
      a.membership = b.membership → a = b := by
    rintro ⟨⟨a,_⟩,b,_⟩ ⟨⟨c,_⟩,d,_⟩ rfl rfl
    rfl
  exact ext _ _ (Cover.singleton_tables _) (Cover.singleton_tables _)

end Values

end SHIGURE.Reconstruction.Coverage
