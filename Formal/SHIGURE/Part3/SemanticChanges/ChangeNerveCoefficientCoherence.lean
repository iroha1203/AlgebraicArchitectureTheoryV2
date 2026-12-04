import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveCoefficientTheoryEvaluation

/-! # The coefficient pseudofunctor on every change-nerve level

Theorem 7.7's coefficient direction is obtained by evaluating the existing
nested coefficient/theory pseudofunctor at a theory, then applying the full
nerve construction. The unit and compositor below identify this actual
pseudofunctor with the existing coefficient transport APIs. In particular its
`map₂_associator`, `map₂_left_unitor`, and `map₂_right_unitor` are the coherence
proofs constructed by `changeNerveFamily` from the evaluated original family.

## Implementation notes

`PrimitiveCoefficientTheoryEvaluation.coefficientFiber` already evaluates
strong transformations and modifications, so evaluation is reused rather than
postulated. The mixed formulas expose the original interchange coherences at
every vertex of a chain through the actual nerve interchange component.
-/

universe u v b bh j jh

namespace SHIGURE.SemanticChanges.CoefficientTheoryFamily

open CategoryTheory CategoryTheory.Functor
open scoped CategoryTheory.Pseudofunctor.StrongTrans
open SHIGURE.ConstrainedChanges.PrimitiveCoefficientTheoryEvaluation

variable {B : Type b} {J : Type j} [Category.{bh} B] [Category.{jh} J]
variable (F : CoefficientTheoryFamily.{b,j,bh,jh,v,u} B J)

/-- Theorem 7.7: the coefficient direction on all finite chains, including its
triple coherence and both units, is induced from the original nested family. -/
def nerveCoefficientFamily (T : J) (n : ℕ) :
    Pseudofunctor (LocallyDiscrete B) Cat.{v,max u v} :=
  changeNerveFamily (coefficientFiber F T) n

/-- The evaluated coefficient nerve uses the original realization category. -/
theorem nerveCoefficientFamily_obj (T : J) (n : ℕ) (R : B) :
    (F.nerveCoefficientFamily T n).obj ⟨R⟩ =
      Cat.of (ChangeNerveGroupoid (F.fiber R T) n) := rfl

/-- The evaluated family's maps are the existing coefficient transport functors
on all chains and every invertible comparison, with equality of functors. -/
theorem nerveCoefficientFamily_map (T : J) (n : ℕ) {R S : B} (b : R ⟶ S) :
    ((F.nerveCoefficientFamily T n).map b.toLoc).toFunctor =
      F.nerveCoefficientChange b T n := rfl

/-- The full unit of the coefficient nerve is exactly the previously defined
unit induced by the original coefficient unit, on every comparison. -/
theorem nerveCoefficientFamily_unit (T : J) (n : ℕ) (R : B) :
    Cat.Hom.toNatIso ((F.nerveCoefficientFamily T n).mapId ⟨R⟩) =
      F.nerveCoefficientUnit R T n := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  apply Core.hom_ext
  apply NatTrans.ext
  funext i
  change ((coefficientFiber F T).mapId ⟨R⟩).hom.toNatTrans.app (X.of.obj i) ≫ 𝟙 _ =
    (F.coefficientUnit R T).hom.app (X.of.obj i) ≫ 𝟙 _
  rw [fiber_unit]
  simp only [Category.comp_id]

/-- The full compositor has the inverse orientation to coefficient composition:
the pseudofunctor compares the composite index with successive transports. -/
theorem nerveCoefficientFamily_composition (T : J) (n : ℕ)
    {R S E : B} (b : R ⟶ S) (c : S ⟶ E) :
    Cat.Hom.toNatIso ((F.nerveCoefficientFamily T n).mapComp b.toLoc c.toLoc) =
      (F.nerveCoefficientComposition b c T n).symm := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  apply Core.hom_ext
  apply NatTrans.ext
  funext i
  change ((coefficientFiber F T).mapComp b.toLoc c.toLoc).hom.toNatTrans.app
      (X.of.obj i) ≫ 𝟙 _ = (F.coefficientComposition b c T).inv.app (X.of.obj i) ≫ 𝟙 _
  rw [fiber_composition]
  simp only [Category.comp_id]

/-- The evaluated family's unit retains the original coefficient unit at every
vertex. Together with the full unit equality this connects both unitor laws. -/
theorem nerveCoefficientFamily_unit_component (T : J) (n : ℕ) (R : B)
    (X : ChangeNerveGroupoid (F.fiber R T) n) (i : Fin (n + 1)) :
    ((((F.nerveCoefficientFamily T n).mapId ⟨R⟩).hom.toNatTrans.app X).iso.app i).hom =
      (F.coefficientUnit R T).hom.app (X.of.obj i) := by
  change ((coefficientFiber F T).mapId ⟨R⟩).hom.toNatTrans.app (X.of.obj i) ≫ 𝟙 _ = _
  rw [Category.comp_id, fiber_unit]

/-- Every component of the full coefficient compositor is the original inverse
coefficient comparison. Its associator law therefore acts on all vertices. -/
theorem nerveCoefficientFamily_composition_component (T : J) (n : ℕ)
    {R S E : B} (b : R ⟶ S) (c : S ⟶ E)
    (X : ChangeNerveGroupoid (F.fiber R T) n) (i : Fin (n + 1)) :
    ((((F.nerveCoefficientFamily T n).mapComp b.toLoc c.toLoc).hom.toNatTrans.app X).iso.app i).hom =
      (F.coefficientComposition b c T).inv.app (X.of.obj i) := by
  change ((coefficientFiber F T).mapComp b.toLoc c.toLoc).hom.toNatTrans.app
    (X.of.obj i) ≫ 𝟙 _ = _
  rw [Category.comp_id, fiber_composition]

/-- The nerve interchange retains the original `χ` at every vertex of every
chain; the simp direction reads this component in the semantic category. -/
@[simp] theorem nerveInterchange_component {R S : B} (b : R ⟶ S)
    {T T' : J} (f : T ⟶ T') (n : ℕ)
    (X : ChangeNerveGroupoid (F.fiber R T') n) (i : Fin (n + 1)) :
    (((F.nerveInterchange b f n).hom.app X).iso.app i).hom =
      (F.interchange b f).hom.app (X.of.obj i) := by
  change 𝟙 _ ≫ (F.interchange b f).hom.app (X.of.obj i) ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- The original interchange/theory-unit equation is retained at every nerve
vertex, with its interchange supplied by the actual nerve natural isomorphism. -/
theorem nerveInterchange_theoryUnit_component {R S : B} (b : R ⟶ S) (T : J) (n : ℕ)
    (X : ChangeNerveGroupoid (F.fiber R T) n) (i : Fin (n + 1)) :
    (F.coefficientChange b T).map ((F.theoryUnit R T).hom.app (X.of.obj i)) ≫
        (((F.nerveInterchange b (𝟙 T) n).hom.app X).iso.app i).hom =
      (F.theoryUnit S T).hom.app ((F.coefficientChange b T).obj (X.of.obj i)) := by
  rw [nerveInterchange_component]
  exact F.interchange_theoryUnit b T (X.of.obj i)

/-- The original interchange/theory-composition equation is retained at all
vertices, including the actual pullback of the chain used in the second `χ`. -/
theorem nerveInterchange_theoryComposition_component {R S : B} (b : R ⟶ S)
    {T₀ T₁ T₂ : J} (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂) (n : ℕ)
    (X : ChangeNerveGroupoid (F.fiber R T₂) n) (i : Fin (n + 1)) :
    (F.coefficientChange b T₀).map ((F.theoryComposition R f g).hom.app (X.of.obj i)) ≫
        (((F.nerveInterchange b (f ≫ g) n).hom.app X).iso.app i).hom =
      (((F.nerveInterchange b f n).hom.app ((F.nerveTheoryPullback R g n).obj X)).iso.app i).hom ≫
        (F.theoryPullback S f).map
          ((((F.nerveInterchange b g n).hom.app X).iso.app i).hom) ≫
        (F.theoryComposition S f g).hom.app ((F.coefficientChange b T₂).obj (X.of.obj i)) := by
  simp only [nerveInterchange_component]
  exact F.interchange_theoryComposition b f g (X.of.obj i)

/-- The original interchange/coefficient-unit equation holds at every chain
vertex, with the actual nerve interchange as its comparison. -/
theorem nerveInterchange_coefficientUnit_component (R : B) {T T' : J} (f : T ⟶ T')
    (n : ℕ) (X : ChangeNerveGroupoid (F.fiber R T') n) (i : Fin (n + 1)) :
    (F.coefficientUnit R T).hom.app ((F.theoryPullback R f).obj (X.of.obj i)) =
      (((F.nerveInterchange (𝟙 R) f n).hom.app X).iso.app i).hom ≫
        (F.theoryPullback R f).map ((F.coefficientUnit R T').hom.app (X.of.obj i)) := by
  rw [nerveInterchange_component]
  exact F.interchange_coefficientUnit R f (X.of.obj i)

/-- The original interchange/coefficient-composition equation is retained at
every vertex of a chain and its actual coefficient image. -/
theorem nerveInterchange_coefficientComposition_component {R S E : B}
    (b : R ⟶ S) (c : S ⟶ E) {T T' : J} (f : T ⟶ T') (n : ℕ)
    (X : ChangeNerveGroupoid (F.fiber R T') n) (i : Fin (n + 1)) :
    (F.coefficientComposition b c T).hom.app ((F.theoryPullback R f).obj (X.of.obj i)) ≫
        (((F.nerveInterchange (b ≫ c) f n).hom.app X).iso.app i).hom =
      (F.coefficientChange c T).map
          ((((F.nerveInterchange b f n).hom.app X).iso.app i).hom) ≫
        (((F.nerveInterchange c f n).hom.app
          ((F.nerveCoefficientChange b T' n).obj X)).iso.app i).hom ≫
        (F.theoryPullback E f).map ((F.coefficientComposition b c T').hom.app (X.of.obj i)) := by
  simp only [nerveInterchange_component]
  exact F.interchange_coefficientComposition b c f (X.of.obj i)

end SHIGURE.SemanticChanges.CoefficientTheoryFamily
