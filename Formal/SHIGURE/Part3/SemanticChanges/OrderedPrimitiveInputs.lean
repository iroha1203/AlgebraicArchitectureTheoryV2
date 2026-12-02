import Formal.SHIGURE.Part2.Realizations.StructureRules

/-!
# Ordered full inputs for primitive replacement programs

Setting 7.1 uses the mode's original typed input. Its ordered full word
is computed from the unit and successive displayed head factors in the
given rule. Passing to the possibly quotient input uses that rule's
specified input comparison. Its epimorphism detects equality of arrows.
-/

open CategoryTheory
open scoped MonoidalCategory

universe u v w t h d

namespace SHIGURE.SemanticChanges

variable {S T : Signature.{u}} {C : Cat.{v,w}} {O : Type t}
variable (r₀ : StructureRule.{u,v,w,t,h,d} S C O)
variable (σ : S.SortType → T.SortType)

/-- Form a word using just the carrier display and the unit and tensor of its ambient category. -/
private def carrierWordOf {D : Cat.{h,d}} (view : C ⥤ D) (monoidal : MonoidalCategory D) :
    List C → D
  | [] => by letI := monoidal; exact 𝟙_ D
  | X :: xs => by letI := monoidal; exact view.obj X ⊗ carrierWordOf view monoidal xs

/-- The ordered formal word of carrier objects in a rule's own diagram
category. This is computed from the empty word and the leftmost position. -/
def orderedCarrierWord : List C → r₀.Ambient :=
  carrierWordOf r₀.view r₀.monoidal

/-- A map at each independently typed position. There is no constructor
for a permutation, including a permutation of two equal sorts. -/
inductive OrderedEntryMaps {C : Cat.{v,w}} : List C → List C → Type (max v w)
  | nil : OrderedEntryMaps (C := C) [] []
  | cons {X Y : C} {xs ys : List C} (head : X ⟶ Y) (tail : OrderedEntryMaps xs ys) :
      OrderedEntryMaps (X :: xs) (Y :: ys)

/-- Tensor the independent entry maps in their original order. -/
def orderedEntryMap : {xs ys : List C} → OrderedEntryMaps xs ys →
    (orderedCarrierWord r₀ xs ⟶ orderedCarrierWord r₀ ys)
  | _, _, .nil => 𝟙 _
  | _, _, .cons f fs => by
    letI := r₀.monoidal
    exact r₀.view.map f ⊗ₘ orderedEntryMap fs

/-- Compute the identification with the actual full input by the nullary
and cons constructors already designated by this rule. -/
def orderedFullInput (A : S.SortType → C) : (Γ : List S.SortType) →
    (r₀.fullInput Γ).obj A ≅ orderedCarrierWord r₀ (Γ.map A)
  | [] => (r₀.fullInput_nil).app A
  | s :: Γ => by
    letI := r₀.monoidal
    exact (r₀.fullInput_cons s Γ).app A ≪≫ (Iso.refl _ ⊗ᵢ orderedFullInput A Γ)

/-- The intrinsic quotient from the ordered positions onto the interpreted
input. Its epi property holds even when points of the unit do not generate. -/
def orderedInputPresentation (Γ : List S.SortType) (A : S.SortType → C) :
    orderedCarrierWord r₀ (Γ.map A) ⟶ (r₀.input Γ).obj A :=
  (orderedFullInput r₀ A Γ).inv ≫ (r₀.inputComparison Γ).app A

instance orderedInputPresentation_epi (Γ : List S.SortType) (A : S.SortType → C) :
    Epi (orderedInputPresentation r₀ Γ A) := by
  letI := r₀.inputComparison_epi Γ A
  unfold orderedInputPresentation
  infer_instance

/-- Agreement on the complete ordered word detects equality of arrows
out of the interpreted input, without a generator or finite carrier. -/
theorem orderedInput_ext (Γ : List S.SortType) (A : S.SortType → C) {Y : r₀.Ambient}
    {f g : (r₀.input Γ).obj A ⟶ Y}
    (h : orderedInputPresentation r₀ Γ A ≫ f = orderedInputPresentation r₀ Γ A ≫ g) :
    f = g := (cancel_epi (orderedInputPresentation r₀ Γ A)).mp h

/-- A carrier list has the very same entries before and after changing names. -/
theorem orderedCarrierList_map (Γ : List S.SortType) (A : T.SortType → C) :
    (Γ.map σ).map A = Γ.map (A ∘ σ) := List.map_map

end SHIGURE.SemanticChanges
