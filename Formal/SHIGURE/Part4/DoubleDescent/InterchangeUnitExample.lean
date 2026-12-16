import Formal.SHIGURE.Part4.DoubleDescent.InterchangeOrders
import Formal.SHIGURE.Part4.DoubleDescent.TransitionExample

/-! # Testing both unit equations on the two labels

On a single diagonal overlap in each direction all four projections
are identities. The mixed square by itself then allows a swap in one
direction, which the corresponding unit equation must exclude.
-/

noncomputable section
namespace SHIGURE.Transition.Grid.UnitExample
open CategoryTheory AlgebraicGeometry Copying MixedSquare.Example
variable (S : Scheme.{0})

/-- The diagonal restriction in both directions. -/
def diagonal : Grid (ZariskiSheaf S) (ZariskiSheaf S) (ZariskiSheaf S) (ZariskiSheaf S) :=
  ⟨𝟭 _, 𝟭 _, 𝟭 _, 𝟭 _, 𝟭 _, 𝟭 _, 𝟭 _, 𝟭 _,
    ⟨Iso.refl _, Iso.refl _⟩, ⟨Iso.refl _, Iso.refl _⟩⟩

/-- The unit equation on a diagonal. -/
def unit : ObjectProperty (Data (𝟭 (ZariskiSheaf S)) (𝟭 _)) := fun A => A.iso.hom = 𝟙 _

/-- Keep the first transition fixed while changing only the second one. -/
def pair (e : two S ≅ two S) : (diagonal S).Double :=
  ⟨two S, Iso.refl _, e, by
    change e.hom ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ e.hom
    simp⟩

/-- An iterated transition before checking the last unit. -/
def row (e : two S ≅ two S) : (diagonal S).Rows (unit S) :=
  ⟨⟨(diagonal S).horizontal.obj (pair S e), rfl⟩, (diagonal S).lift (pair S e)⟩

/-- The two tests agree in the simultaneous and iterated presentations.
The same actual overlap separates the passing and failing cases. -/
theorem distinguish (x : S) :
    (diagonal S).both (unit S) (unit S) (pair S (Iso.refl _)) ∧
    ¬ (diagonal S).both (unit S) (unit S) (pair S (MixedSquare.Example.swap S)) ∧
    (diagonal S).remaining (unit S) (unit S) (row S (Iso.refl _)) ∧
    ¬ (diagonal S).remaining (unit S) (unit S) (row S (MixedSquare.Example.swap S)) :=
  ⟨⟨rfl, rfl⟩, fun h => swap_ne S x h.2, rfl, swap_ne S x⟩

/-- A simultaneous datum with both unit equations. -/
def chart : (diagonal S).Checked (unit S) (unit S) := ⟨pair S (Iso.refl _), rfl, rfl⟩

/-- A map of this datum whose underlying transition map collapses the two labels. -/
def collapse : chart S ⟶ chart S :=
  ObjectProperty.homMk ⟨(Transition.Example.collapse S).app,
    (Transition.Example.collapse S).comm, (Transition.Example.collapse S).comm⟩

/-- Both orders keep the noninvertible local map. -/
theorem preserves :
    (((diagonal S).exchange (unit S) (unit S)).functor.map
      (((diagonal S).first (unit S) (unit S)).functor.map (collapse S))).hom.app.hom.app =
        (Transition.Example.collapse S).app := rfl

end SHIGURE.Transition.Grid.UnitExample
