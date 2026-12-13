import Formal.SHIGURE.Part3.ConstrainedChanges.CoconeCompletionEquivalence
import Mathlib.CategoryTheory.Category.Pointed

/-! # Square completions and isomorphisms of pointed types

A span in any category determines the fixed part of a square.
The core of the category of pointed types admits a direct description
of its arrows as point-preserving bijections.
-/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits

/-- The square example in an arbitrary ambient category, including all
non-strict fixed identifications and all comparisons. -/
def squareCompletionEquivalence {A : Type u} [Category.{v} A]
    {a b c : A} (f : a ⟶ b) (g : a ⟶ c) :
    Core (PushoutCocone f g) ≌ FixedSquareCompletion f g :=
  coconeCompletionEquivalence (span f g)

/-- The comparison maps in `Core Pointed` are exactly point-preserving
set bijections, with no cardinality restriction on the pointed types. -/
def pointedCoreHomEquiv (X Y : Pointed.{u}) :
    ((Core.mk X) ⟶ (Core.mk Y)) ≃ {e : X ≃ Y // e X.point = Y.point} where
  toFun β := ⟨((forget Pointed).mapIso β.iso).toEquiv, β.iso.hom.map_point⟩
  invFun e := CoreHom.mk (Pointed.Iso.mk e.val e.property)
  left_inv β := by
    apply Core.hom_ext
    apply Pointed.Hom.ext
    rfl
  right_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rfl

end SHIGURE.ConstrainedChanges
