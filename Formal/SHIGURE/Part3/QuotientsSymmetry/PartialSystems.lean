import Mathlib.Data.PFun
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.Basic

/-!
# Partial unary systems and separated totalization

Construction 9.19 uses partial maps with their actual domains. Morphisms preserve
and reflect these domains. Undefined values receive a fresh observation in
`Option O`, so a morphism of totalizations cannot send a defined state to bottom.

## Implementation notes

Operations use mathlib `PFun`, rather than partial maps with arbitrarily chosen
default values. `Option` is used only for the separated totalization. The
category of totalizations retains the original systems as its objects, as in
the phrase “totalizations of this form” in Construction 9.19.
-/

universe u

namespace SHIGURE.QuotientsSymmetry

open CategoryTheory

/-- Construction 9.19: a state set, named partial unary operations, and observation. -/
structure PartialUnarySystem (E O : Type u) where
  /-- The state set, which can be empty. -/
  State : Type u
  /-- The named partial operation, including its domain. -/
  operation : E → State →. State
  /-- The observation at a state. -/
  observe : State → O

namespace PartialUnarySystem

variable {E O : Type u}

/-- Section 9.6: a map preserving observations, operation values, and exact domains. -/
@[ext]
structure Hom (A B : PartialUnarySystem E O) where
  /-- The map of the state sets. -/
  toFun : A.State → B.State
  /-- The domain is preserved and reflected. -/
  domain_iff (e : E) (x : A.State) :
    (A.operation e x).Dom ↔ (B.operation e (toFun x)).Dom
  /-- Every defined operation value is preserved. -/
  operation_comm (e : E) (x : A.State) (hx : (A.operation e x).Dom) :
    toFun ((A.operation e x).get hx) =
      (B.operation e (toFun x)).get ((domain_iff e x).mp hx)
  /-- The observation is preserved. -/
  observe_comm (x : A.State) : B.observe (toFun x) = A.observe x

/-- Identity preserves and reflects every operation domain. -/
def Hom.id (A : PartialUnarySystem E O) : Hom A A where
  toFun := _root_.id
  domain_iff _ _ := Iff.rfl
  operation_comm _ _ _ := rfl
  observe_comm _ := rfl

/-- Composition of the exact-domain morphisms in Section 9.6. -/
def Hom.comp {A B C : PartialUnarySystem E O} (f : Hom A B) (g : Hom B C) : Hom A C where
  toFun := g.toFun ∘ f.toFun
  domain_iff e x := (f.domain_iff e x).trans (g.domain_iff e (f.toFun x))
  operation_comm e x hx := by
    rw [Function.comp_apply, f.operation_comm, g.operation_comm]
    rfl
  observe_comm x := (g.observe_comm (f.toFun x)).trans (f.observe_comm x)

/-- Partial unary systems form the category used in Section 9.6. -/
instance : Category (PartialUnarySystem E O) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := by intros; apply Hom.ext; rfl
  comp_id := by intros; apply Hom.ext; rfl
  assoc := by intros; apply Hom.ext; rfl

/-- Finite-word evaluation, with letters listed in execution order. -/
def run (A : PartialUnarySystem E O) : List E → A.State → Part A.State
  | [], x => Part.some x
  | e :: w, x => (A.operation e x).bind (A.run w)

/-- The empty word is the everywhere-defined identity partial map. -/
@[simp] theorem run_nil (A : PartialUnarySystem E O) (x : A.State) :
    A.run [] x = Part.some x := rfl

/-- Prepending a letter executes it before the remaining word. -/
@[simp] theorem run_cons (A : PartialUnarySystem E O) (e : E) (w : List E) (x : A.State) :
    A.run (e :: w) x = (A.operation e x).bind (A.run w) := rfl

/-- Construction 9.19: undefined operation values and bottom are sent to bottom. -/
noncomputable def totalOperation (A : PartialUnarySystem E O) (e : E) :
    Option A.State → Option A.State := by
  classical
  exact fun x => x.bind fun y => (A.operation e y).toOption

/-- Construction 9.19: bottom has the new observation, distinct from all original ones. -/
def totalObserve (A : PartialUnarySystem E O) : Option A.State → Option O :=
  Option.map A.observe

/-- Construction 9.19 iterates total operations on optional states so a failed step remains visible
through the rest of the word. -/
noncomputable def totalRun (A : PartialUnarySystem E O) :
    List E → Option A.State → Option A.State
  | [], x => x
  | e :: w, x => A.totalRun w (A.totalOperation e x)

/-- The new observation separates each original state from bottom. -/
theorem totalObserve_some_ne_none (A : PartialUnarySystem E O) (x : A.State) :
    A.totalObserve (some x) ≠ A.totalObserve none := by
  simp [totalObserve]

/-- Construction 9.19: extension of a state map fixes bottom. -/
def Hom.totalMap {A B : PartialUnarySystem E O} (f : Hom A B) :
    Option A.State → Option B.State := Option.map f.toFun

/-- Totalized arrows are precisely operation/observation preserving maps fixing bottom. -/
@[ext]
structure TotalHom (A B : PartialUnarySystem E O) where
  /-- The state map on the separated totalizations. -/
  toFun : Option A.State → Option B.State
  /-- Bottom is fixed. -/
  map_none : toFun none = none
  /-- All totalized operations commute. -/
  operation_comm (e : E) (x : Option A.State) :
    toFun (A.totalOperation e x) = B.totalOperation e (toFun x)
  /-- The separated observation is preserved. -/
  observe_comm (x : Option A.State) : B.totalObserve (toFun x) = A.totalObserve x

/-- An exact-domain map commutes with the separated total operations. -/
theorem Hom.totalMap_operation {A B : PartialUnarySystem E O} (f : Hom A B)
    (e : E) (x : Option A.State) :
    f.totalMap (A.totalOperation e x) = B.totalOperation e (f.totalMap x) := by
  classical
  cases x with
  | none => rfl
  | some x =>
    by_cases hx : (A.operation e x).Dom
    · have hy := (f.domain_iff e x).mp hx
      simp [Hom.totalMap, totalOperation, Part.toOption, hx, hy, f.operation_comm]
    · have hy : ¬ (B.operation e (f.toFun x)).Dom :=
        fun h => hx ((f.domain_iff e x).mpr h)
      simp [Hom.totalMap, totalOperation, Part.toOption, hx, hy]

/-- Construction 9.19 extends an actual partial-system morphism to its totalization. -/
def Hom.toTotalHom {A B : PartialUnarySystem E O} (f : Hom A B) : TotalHom A B where
  toFun := f.totalMap
  map_none := rfl
  operation_comm := f.totalMap_operation
  observe_comm x := by
    cases x with
    | none => rfl
    | some x => exact congrArg some (f.observe_comm x)

/-- The separated observation forces an original state to have an original image. -/
theorem TotalHom.exists_image {A B : PartialUnarySystem E O} (f : TotalHom A B)
    (x : A.State) : ∃ y : B.State, f.toFun (some x) = some y := by
  cases h : f.toFun (some x) with
  | none =>
    have eq := f.observe_comm (some x)
    rw [h] at eq
    cases eq
  | some y => exact ⟨y, rfl⟩

/-- Construction 9.19: finite-word totalization records its exact partial value. -/
theorem totalRun_none (A : PartialUnarySystem E O) (w : List E) :
    A.totalRun w none = none := by
  induction w with
  | nil => rfl
  | cons e w ih => exact ih

/-- Construction 9.19: finite-word totalization records its exact partial value. -/
theorem totalRun_eq_toOption (A : PartialUnarySystem E O) (w : List E) (x : A.State) :
    A.totalRun w (some x) = (by classical exact (A.run w x).toOption) := by
  classical
  induction w generalizing x with
  | nil => simp [totalRun, run]
  | cons e w ih =>
    change A.totalRun w (A.operation e x).toOption =
      ((A.operation e x).bind (A.run w)).toOption
    rw [Part.bind_toOption]
    cases h : (A.operation e x).toOption with
    | none => exact totalRun_none A w
    | some y => exact ih y

/-- Construction 9.19: absence of bottom is precisely full executability of the word. -/
theorem totalRun_ne_none_iff (A : PartialUnarySystem E O) (w : List E) (x : A.State) :
    A.totalRun w (some x) ≠ none ↔ (A.run w x).Dom := by
  classical
  rw [totalRun_eq_toOption]
  simp only [ne_eq, Part.toOption_eq_none_iff, not_not]

/-- All totalized maps come uniquely from exact-domain partial maps. -/
theorem totalHom_bijective (A B : PartialUnarySystem E O) :
    Function.Bijective (fun f : Hom A B => f.toTotalHom) := by
  classical
  constructor
  · intro f g h
    apply Hom.ext
    funext x
    exact Option.some.inj (congrArg (fun k : TotalHom A B => k.toFun (some x)) h)
  · intro f
    choose g hg using f.exists_image
    have hop (e : E) (x : A.State) :
        f.toFun (A.operation e x).toOption = (B.operation e (g x)).toOption := by
      have h := f.operation_comm e (some x)
      change f.toFun (A.operation e x).toOption =
        B.totalOperation e (f.toFun (some x)) at h
      rw [hg] at h
      exact h
    have hdom (e : E) (x : A.State) :
        (A.operation e x).Dom ↔ (B.operation e (g x)).Dom := by
      constructor
      · intro hx
        by_contra hy
        have h := hop e x
        rw [Part.Dom.toOption hx, hg, Part.toOption_eq_none_iff.mpr hy] at h
        cases h
      · intro hy
        by_contra hx
        have h := hop e x
        rw [Part.toOption_eq_none_iff.mpr hx, f.map_none, Part.Dom.toOption hy] at h
        cases h
    let gHom : Hom A B :=
      { toFun := g
        domain_iff := hdom
        operation_comm := fun e x hx => by
          have h := hop e x
          rw [Part.Dom.toOption hx, hg, Part.Dom.toOption ((hdom e x).mp hx)] at h
          exact Option.some.inj h
        observe_comm := fun x => by
          have h := f.observe_comm (some x)
          rw [hg] at h
          exact Option.some.inj h }
    refine ⟨gHom, ?_⟩
    apply TotalHom.ext
    funext x
    cases x with
    | none => exact f.map_none.symm
    | some x => exact (hg x).symm

end PartialUnarySystem

end SHIGURE.QuotientsSymmetry
