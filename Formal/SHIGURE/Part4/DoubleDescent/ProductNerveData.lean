import Formal.SHIGURE.Part4.DoubleDescent.TransitionData
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! # One direction at all indices of the other direction in Definition 10.4

## Implementation notes

The other index can range over charts or overlaps. We use dependent
products because different members of a cover can have different
categories. On overlaps it is useful to keep the full transition
category before testing any equations.
-/

noncomputable section
namespace SHIGURE.Transition.Family
open CategoryTheory
universe w u v u' v' a b
variable {I : Type w} {C : I → Type u} {D : I → Type u'}
  [∀ i, Category.{v} (C i)] [∀ i, Category.{v'} (D i)]
  (p q : ∀ i, C i ⥤ D i)

/-- A single simultaneous comparison on all overlaps. -/
abbrev Raw := Data (Functor.pi p) (Functor.pi q)

/-- Evaluate a simultaneous transition, including its square. -/
def atIndex (i : I) : Raw p q ⥤ Data (p i) (q i) where
  obj X := ⟨X.obj i, Pi.isoApp X.iso i⟩
  map f := ⟨f.app i, congrFun f.comm i⟩

/-- Bundle the untested families on overlaps. -/
def bundle : (∀ i, Data (p i) (q i)) ⥤ Raw p q where
  obj X := ⟨fun i => (X i).obj, Pi.isoMk fun i => (X i).iso⟩
  map f := ⟨fun i => (f i).app, funext fun i => (f i).comm⟩

variable (P : ∀ i, ObjectProperty (Data (p i) (q i)))

/-- Impose the single direction tests at every remaining index. -/
def valid : ObjectProperty (Raw p q) :=
  fun X => ∀ i, P i ((atIndex p q i).obj X)

/-- The same construction on charts, retaining every equation. -/
def checked : (∀ i, (P i).FullSubcategory) ⥤ (valid p q P).FullSubcategory where
  obj X := ⟨(bundle p q).obj (fun i => (X i).obj), fun i => (X i).property⟩
  map f := ObjectProperty.homMk ((bundle p q).map (fun i => (f i).hom))

end SHIGURE.Transition.Family
