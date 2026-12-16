import Formal.SHIGURE.Part4.DoubleDescent.TransitionEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.MixedSquareExample

/-! # Distinct comparison isomorphisms on a constant overlap

## Implementation notes

Even with both changes of category equal to the identity, the source
and target comparisons need not coincide. On a constant overlap the
transported identity condition can be distinguished from the original
one at a single point.
-/

noncomputable section
namespace SHIGURE.Transition.TransportExample
open AlgebraicGeometry CategoryTheory Copying MixedSquare.Example

variable (S : Scheme.{0})

/-- A constant overlap over a varying chart. -/
def edge : ZariskiSheaf S ⥤ ZariskiSheaf S := (Functor.const _).obj (two S)

/-- Only the source comparison exchanges the two labels. -/
def comparison : Change (edge S) (edge S) (edge S) (edge S) (𝟭 _) (𝟭 _) where
  src := NatIso.ofComponents (fun _ => swap S) (by intros; simp [edge])
  tgt := Iso.refl _

/-- Prescribe a transition on the overlap. -/
def prescribed (e : two S ≅ two S) : ObjectProperty (Data (edge S) (edge S)) :=
  fun A => A.iso.hom = e.hom

/-- The original equation detects exactly the transported equation. -/
theorem detect (A : Data (edge S) (edge S)) :
    prescribed S (Iso.refl _) A ↔ prescribed S (swap S) ((comparison S).move A) := by
  change A.iso.hom = 𝟙 _ ↔ (swap S).hom ≫ A.iso.hom ≫ 𝟙 _ = (swap S).hom
  rw [Category.comp_id]
  constructor
  · intro h
    rw [h]
    exact Category.comp_id (swap S).hom
  · intro h
    apply (cancel_epi (swap S).hom).mp
    exact h.trans (Category.comp_id (swap S).hom).symm

/-- Keeping the original equation on both sides would exclude the transported chart. -/
theorem distinct (x : S) :
    ¬ prescribed S (Iso.refl _) ((comparison S).move ⟨two S, Iso.refl _⟩) := by
  change ¬ (swap S).hom ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  rw [Category.comp_id, Category.comp_id]
  exact swap_ne _ x

/-- The changed equation gives an equivalence including all chart maps. -/
theorem equivalence :
    (TensorLaws.restrict (comparison S).apply (prescribed S (Iso.refl _))
      (prescribed S (swap S)) (detect S)).IsEquivalence := by
  apply (comparison S).checked
  intro A B e h
  have w : 𝟙 _ ≫ B.iso.hom = A.iso.hom ≫ 𝟙 _ := e.hom.comm
  rw [Category.id_comp, Category.comp_id] at w
  exact w.trans h

end SHIGURE.Transition.TransportExample
