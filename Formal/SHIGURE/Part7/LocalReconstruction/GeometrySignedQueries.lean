import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySignedSeparation
import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySignedActions

/-! # Joint graph queries for the two signed modes of Example 22.2b

## Implementation notes

Use ordered pairs of typed points in each variance. An inverse graph of a
bijection is the transpose of the same test. In particular raw queries have
the final name first. The explicit mode additionally has a bit for each of
the three components of every actual action. Those bits have a common
interpretation by two forward queries with a shared source-fiber element.
The same interpretation applied to relational composites computes the
composite without choosing any auxiliary presentations.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

open CategoryTheory

variable {L : Type u} {m : Mode} {glue diagrams : Bool}

/-- Endpoints are fixed before a query is made. No map between them is an input. -/
inductive SignedQuery (D E : Declarations.{u,v} L) : Mode → Type (max u v)
  /-- All forward graph pairs, including failures at the candidate indices. -/
  | forward {m} (x : Forward D) (y : Forward E) : SignedQuery D E m
  /-- Return pairs, including all names of the final chart. -/
  | reverse {m} (y : Reverse E) (x : Reverse D) : SignedQuery D E m
  /-- A support bit for an arbitrary triple. -/
  | support (i j : D.Ctx) (g : FiberArrow D.real i j) (k l : E.Ctx)
      (y : E.real.Support k) (z : E.real.Support l) : SignedQuery D E .explicit
  /-- A realized axis bit. -/
  | axis (i j : D.Ctx) (g : FiberArrow D.real i j) (k l : E.Ctx)
      (y : E.real.Axis k) (z : E.real.Axis l) : SignedQuery D E .explicit
  /-- An observable bit with the order of the endpoints reversed. -/
  | observable (i j : D.Ctx) (g : FiberArrow D.real i j) (k l : E.Ctx)
      (y : E.real.Observable k) (z : E.real.Observable l) : SignedQuery D E .explicit

namespace SignedQuery

variable {D E : Declarations.{u,v} L}

/-- Evaluate a query on two relations, with no totality or preservation assumptions. -/
def evaluate (d : Forward D → Forward E → Prop) (r : Reverse E → Reverse D → Prop) :
    SignedQuery D E m → Prop
  | .forward x y => d x y
  | .reverse y x => r y x
  | .support i j g k l y z =>
      ∃ x, d (.support i x) (.support k y) ∧ d (.support j (g.support x)) (.support l z)
  | .axis i j g k l y z =>
      ∃ x, d (.axis i x) (.axis k y) ∧ d (.axis j (g.axis x)) (.axis l z)
  | .observable i j g k l y z =>
      ∃ x, d (.realized j x) (.realized k y) ∧ d (.realized i (g.observable x)) (.realized l z)

variable {X Y Z : SignedRecord.{u,v} m glue diagrams L}

/-- The answer depends only on the two directed point graphs. -/
def answer (f : X ⟶ Y) : SignedQuery X.record.basic.names Y.record.basic.names m → Prop :=
  evaluate (fun x y => f.val.forward x = y) (fun y x => f.val.reverse y = x)

/-- Forward slots on an arbitrary signed comparison. -/
theorem forward_iff (f : X ⟶ Y) (x : Forward X.record.basic.names)
    (y : Forward Y.record.basic.names) : answer f (.forward x y) ↔ f.val.forward x = y := Iff.rfl

/-- Backward slots use the return comparison, wherever the final name lies. -/
theorem reverse_iff (f : X ⟶ Y) (y : Reverse Y.record.basic.names)
    (x : Reverse X.record.basic.names) : answer f (.reverse y x) ↔ f.val.reverse y = x := Iff.rfl

/-- Every primitive comparison, including the inverse directions of bijections,
is determined by the answers. -/
theorem answer_injective :
    Function.Injective (answer (X := X) (Y := Y)) := by
  intro a b h
  apply Subtype.ext
  apply SignedMap.points_ext
  · intro x
    apply (forward_iff a x _).mp
    rw [h]
    exact (forward_iff _ _ _).mpr rfl
  · intro y
    apply (reverse_iff a y _).mp
    rw [h]
    exact (reverse_iff _ _ _).mpr rfl

/-- The two diagonal relations compute all identity answers. -/
theorem identity (X : SignedRecord.{u,v} m glue diagrams L) :
    answer (𝟙 X) = evaluate Eq Eq := by
  have h : (SignedMap.identity X.record).forward = id := funext (SignedMap.forward_identity X.record)
  have k : (SignedMap.identity X.record).reverse = id := funext (SignedMap.reverse_identity X.record)
  change evaluate (fun x y => (SignedMap.identity X.record).forward x = y)
    (fun y x => (SignedMap.identity X.record).reverse y = x) = _
  rw [h, k]
  rfl

/-- Formula (22.1) on every query. The return graph has the opposite variance.
An action query uses two such chains, with a common argument of the triple. -/
theorem comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    answer (f ≫ g) = evaluate
      (fun x z => ∃ y, answer f (.forward x y) ∧ answer g (.forward y z))
      (fun z x => ∃ y, answer g (.reverse z y) ∧ answer f (.reverse y x)) := by
  apply congrArg₂ (evaluate (D := X.record.basic.names) (E := Z.record.basic.names) (m := m))
  · funext x z
    apply propext
    change (f.val.comp g.val).forward x = z ↔ _
    rw [SignedMap.forward_comp]
    exact ⟨fun h => ⟨f.val.forward x, (forward_iff _ _ _).2 rfl, (forward_iff _ _ _).2 h⟩, by
      rintro ⟨y, hy, hz⟩
      rw [(forward_iff _ _ _).1 hy]
      exact hz⟩
  · funext z x
    apply propext
    change (f.val.comp g.val).reverse z = x ↔ _
    rw [SignedMap.reverse_comp]
    exact ⟨fun h => ⟨g.val.reverse z, (reverse_iff _ _ _).2 rfl, (reverse_iff _ _ _).2 h⟩, by
      rintro ⟨y, hy, hx⟩
      rw [(reverse_iff _ _ _).1 hy]
      exact hx⟩

section Actions

variable {A B : SignedRecord.{u,v} .explicit glue diagrams L} (f : A ⟶ B)
  {i j : A.record.basic.names.Ctx} (g : FiberArrow A.record.basic.names.real i j)
  (k l : B.record.basic.names.Ctx)

/-- The input of the support function is recovered from the support graph. -/
theorem support_iff (y : B.record.basic.names.real.Support k)
    (z : B.record.basic.names.real.Support l) :
    answer f (.support i j g k l y z) ↔
      ∃ x, f.val.forward (.support i x) = .support k y ∧
        f.val.forward (.support j (g.support x)) = .support l z := Iff.rfl

/-- The input of the axis function is recovered from the axis graph. -/
theorem axis_iff (y : B.record.basic.names.real.Axis k) (z : B.record.basic.names.real.Axis l) :
    answer f (.axis i j g k l y z) ↔
      ∃ x, f.val.forward (.axis i x) = .axis k y ∧
        f.val.forward (.axis j (g.axis x)) = .axis l z := Iff.rfl

/-- The observable input uses the second endpoint of the original triple. -/
theorem observable_iff (y : B.record.basic.names.real.Observable k)
    (z : B.record.basic.names.real.Observable l) :
    answer f (.observable i j g k l y z) ↔
      ∃ x, f.val.forward (.realized j x) = .realized k y ∧
        f.val.forward (.realized i (g.observable x)) = .realized l z := Iff.rfl

end Actions

end SignedQuery

end SHIGURE.Reconstruction.Geometry
