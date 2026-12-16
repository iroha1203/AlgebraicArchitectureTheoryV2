import Formal.SHIGURE.Part4.Ariadne.ThirdShift
import Formal.SHIGURE.Part4.Ariadne.MovedCompletion
import Formal.SHIGURE.Part4.Ariadne.MovedEquivalence

/-! # Fixed identifications and the counit in the three-element example of Proposition 11.5a

The fixed part contains both endpoints but omits the forbidden edge.
At the target, the comparison of displayed diagrams translates by one
and the new identification translates back, as required by (8.2).
-/

noncomputable section
namespace SHIGURE.Ariadne.ThreeExample
open CategoryTheory

/-- The source retains the strict identification in Proposition 11.5a. -/
theorem identification_source :
    (record.identification fixed).hom.app (Shape.vertex layout.P.skeleton ⟨.p, trivial⟩) =
      𝟙 (SingleObj.star Translations) :=
  record.identification_app fixed ⟨.p, trivial⟩

/-- At the target the identification of the recorded diagram undoes the translation. -/
theorem identification_target :
    (record.identification fixed).hom.app (Shape.vertex layout.P.skeleton ⟨.q, trivial⟩) =
      (tau⁻¹ : Translations) :=
  record.identification_app fixed ⟨.q, trivial⟩

/-- Compare the strict record to the moved one by the counit of Proposition 11.5a. -/
def comparison : repair.record ⟶ record :=
  (recordEquivalence frame layout ∅).counitIso.hom.app record

/-- The counit leaves the physical repair unchanged at both vertices. -/
theorem counit_beta (x : Vertex) : comparison.beta.app x = 1 := rfl

/-- On the displayed source the counit still acts by the identity. -/
theorem counit_gamma_source :
    comparison.gamma.hom.app (Shape.vertex cells .p) = 𝟙 (SingleObj.star Translations) :=
  source

/-- The displayed target detects the nonzero component of the counit. -/
theorem counit_gamma_target :
    comparison.gamma.hom.app (Shape.vertex cells .q) = tau :=
  target

/-- Equation (8.2) at the moved vertex recovers the strict identification. -/
theorem fixed_square_target :
    comparison.gamma.hom.app (Shape.vertex cells .q) ≫
      (record.identification fixed).hom.app (Shape.vertex layout.P.skeleton ⟨.q, trivial⟩) =
        𝟙 (SingleObj.star Translations) := by
  have h := NatTrans.congr_app (congrArg Iso.hom (Moved.fixed_square fixed comparison))
    (Shape.vertex layout.P.skeleton ⟨.q, trivial⟩)
  exact h.trans (repair.record.identification_app fixed ⟨.q, trivial⟩)

end SHIGURE.Ariadne.ThreeExample
