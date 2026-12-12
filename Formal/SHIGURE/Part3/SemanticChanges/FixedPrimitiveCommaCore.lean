import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Products.Basic

/-! # Independent primitive maps and the native fixed-pullback comma core

The two endpoint models and their primitive map are supplied independently.
A fiberwise equivalence given by the native primitive model-map API evaluates
these data into the actual comma category. A comparison is a pair of model
isomorphisms satisfying the original carrier square. Composition and inverse
are inherited from the comma core after classifying all of its comparisons.

## Implementation notes

The induced category inherits composition and inverses from the actual
comma core of Theorem 7.6. Defining Hom directly by pairs of primitive
isomorphisms would require a second verification of those category laws.
`FixedPrimitiveChange.Comparison.homEquiv` exposes the primitive pair and square on the inherited Hom.
-/

universe u v w h j

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory

/-- The original independent endpoint models and the preserving primitive map. -/
structure FixedPrimitiveChange {C : Type u} {D : Type v} (State : C → D → Type w) where
  /-- The independent original source model. -/
  source : C
  /-- The independent original target model, before applying the interpretation. -/
  target : D
  /-- The original primitive carrier maps and the translated preservation equations. -/
  state : State source target

namespace FixedPrimitiveChange

variable {C : Type u} {D : Type v} [Category.{h} C] [Category.{j} D]
  {F : D ⥤ C} {State : C → D → Type w}

/-- The actual comma category of changes with this fixed pullback. -/
abbrev NativeComma (F : D ⥤ C) := Comma (𝟭 C) F

variable (read : ∀ A B, State A B ≃ (A ⟶ F.obj B))

/-- Evaluate the primitive map between the two original endpoint models. -/
def toComma (X : FixedPrimitiveChange State) : NativeComma F :=
  ⟨X.source, X.target, read X.source X.target X.state⟩

/-- Read all original endpoint data and the primitive map of a native change. -/
def ofComma (X : NativeComma F) : FixedPrimitiveChange State :=
  ⟨X.left, X.right, (read X.left X.right).symm X.hom⟩

/-- Evaluation and readout recover all of the original primitive data. -/
def objectEquiv : FixedPrimitiveChange State ≃ Core (NativeComma F) where
  toFun X := ⟨toComma read X⟩
  invFun X := ofComma read X.of
  left_inv := by
    rintro ⟨A, B, state⟩
    change FixedPrimitiveChange.mk A B ((read A B).symm (read A B state)) = _
    rw [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨⟨A, B, hom⟩⟩
    change Core.mk (⟨A, B, read A B ((read A B).symm hom)⟩ : NativeComma F) = _
    rw [Equiv.apply_symm_apply]

/-- All primitive changes and every invertible comparison at the original interpretation. -/
abbrev ComparisonGroupoid := InducedCategory (Core (NativeComma F)) (objectEquiv read)

/-- The original primitive changes present the entire native fixed-pullback comma core. -/
def comparisonEquivalence : ComparisonGroupoid read ≌ Core (NativeComma F) :=
  Equivalence.induced (objectEquiv read)

/-- The two-endpoint functor retains both original models and both comparison isomorphisms. -/
def endpoints : ComparisonGroupoid read ⥤ Core C × Core D where
  obj X := (⟨X.source⟩, ⟨X.target⟩)
  map g := (⟨Comma.leftIso g.hom.iso⟩, ⟨Comma.rightIso g.hom.iso⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The independent original source and target isomorphisms with their carrier square. -/
structure Comparison {X Y : FixedPrimitiveChange State}
    (Square : (X.source ≅ Y.source) → (X.target ≅ Y.target) → Prop) where
  /-- The original model isomorphism at the source. -/
  sourceIso : X.source ≅ Y.source
  /-- The independent original model isomorphism at the target. -/
  targetIso : X.target ≅ Y.target
  /-- The square at each of the original and translated carrier sorts. -/
  comm : Square sourceIso targetIso

namespace Comparison

variable {X Y : FixedPrimitiveChange State}
  {Square : (X.source ≅ Y.source) → (X.target ≅ Y.target) → Prop}

/-- The two endpoint isomorphisms determine a comparison when the carrier square holds. -/
theorem ext {f g : Comparison Square}
    (left : f.sourceIso = g.sourceIso) (right : f.targetIso = g.targetIso) : f = g := by
  cases f
  cases g
  cases left
  cases right
  rfl

/-- A carrier square equivalent to the native square recovers all native comma isomorphisms. -/
def commaIsoEquiv (square_iff : ∀ a b, Square a b ↔
    a.hom ≫ read Y.source Y.target Y.state = read X.source X.target X.state ≫ F.map b.hom) :
    Comparison Square ≃ (toComma read X ≅ toComma read Y) where
  toFun c := Comma.isoMk c.sourceIso c.targetIso ((square_iff _ _).1 c.comm)
  invFun c := ⟨Comma.leftIso c, Comma.rightIso c, (square_iff _ _).2 c.hom.w⟩
  left_inv := by
    intro c
    apply Comparison.ext <;> apply Iso.ext <;> rfl
  right_inv := by
    intro c
    apply Iso.ext
    apply Comma.hom_ext <;> rfl

variable {X Y : ComparisonGroupoid read}
  {Square : (X.source ≅ Y.source) → (X.target ≅ Y.target) → Prop}

/-- The groupoid Hom consists of all independent endpoint comparisons with their carrier square. -/
def homEquiv (square_iff : ∀ a b, Square a b ↔
    a.hom ≫ read Y.source Y.target Y.state = read X.source X.target X.state ≫ F.map b.hom) :
    Comparison Square ≃ (X ⟶ Y) :=
  (commaIsoEquiv read square_iff).trans {
    toFun := fun c => InducedCategory.homMk ⟨c⟩
    invFun := fun g => g.hom.iso
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- Construction retains the complete source isomorphism. -/
@[simp] theorem homEquiv_source (square_iff : ∀ a b, Square a b ↔
    a.hom ≫ read Y.source Y.target Y.state = read X.source X.target X.state ≫ F.map b.hom)
    (c : Comparison Square) :
    ((endpoints read).map (homEquiv read square_iff c)).1.iso = c.sourceIso := by
  apply Iso.ext
  rfl

/-- Construction retains the complete independent target isomorphism. -/
@[simp] theorem homEquiv_target (square_iff : ∀ a b, Square a b ↔
    a.hom ≫ read Y.source Y.target Y.state = read X.source X.target X.state ≫ F.map b.hom)
    (c : Comparison Square) :
    ((endpoints read).map (homEquiv read square_iff c)).2.iso = c.targetIso := by
  apply Iso.ext
  rfl

end Comparison
end FixedPrimitiveChange
end SHIGURE.SemanticChanges
