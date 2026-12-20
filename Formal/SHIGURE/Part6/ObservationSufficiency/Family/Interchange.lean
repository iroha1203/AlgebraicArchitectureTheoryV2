import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Vertical

/-! # Input isomorphisms and coefficient arrows

## Implementation notes

The input groupoids in Construction 20.5 can vary pseudofunctorially over
coefficients. Their Grothendieck category supplies a joint base without any
strictification of inputs. The equalities below derive the required mixed
squares from the unit and composition laws of that category. No normalization
of the given coefficient comparisons is imposed.
-/

universe b h v u

noncomputable section

namespace SHIGURE.SolutionFamily

open CategoryTheory CategoryTheory.Pseudofunctor

variable {B : Type b} [Category.{h} B]
  (G : Pseudofunctor (LocallyDiscrete B) Cat.{v,u})

/-- Composing the canonical lift with a vertical comparison gives that
comparison as the second component, even for a nontrivial unitor. -/
theorem push_comp_vertical (x : Grothendieck G) {b : B} (s : x.base ⟶ b)
    {y : G.obj ⟨b⟩} (γ : (G.map s.toLoc).toFunctor.obj x.fiber ⟶ y) :
    pushHom x s ≫ (atInput G b).map γ = (⟨s, γ⟩ : x ⟶ (atInput G b).obj y) := by
  apply hom_ext (Category.comp_id s)
  have w := Grothendieck.Hom.congr (Category.comp_id (pushHom x s))
  simpa only [Grothendieck.categoryStruct_comp_fiber, Grothendieck.categoryStruct_id_fiber,
    atInput_map_fiber, pushHom_base, pushHom_fiber, push_base, push_fiber, Category.assoc,
    Category.id_comp] using congrArg (fun f => f ≫ γ) w

/-- A vertical comparison followed by the coefficient lift has second
component given by the actual action on input arrows. -/
theorem vertical_comp_push {a b : B} (s : a ⟶ b) {x y : G.obj ⟨a⟩} (γ : x ⟶ y) :
    (atInput G a).map γ ≫ pushHom ((atInput G a).obj y) s =
      (⟨s, (G.map s.toLoc).toFunctor.map γ⟩ :
        (atInput G a).obj x ⟶ push ((atInput G a).obj y) s) := by
  apply hom_ext (Category.id_comp s)
  have w := Grothendieck.Hom.congr (Category.id_comp
    (⟨s, (G.map s.toLoc).toFunctor.map γ⟩ :
      (atInput G a).obj x ⟶ push ((atInput G a).obj y) s))
  simpa only [Grothendieck.categoryStruct_comp_fiber, Grothendieck.categoryStruct_id_fiber,
    atInput_map_fiber, atInput_map_base, pushHom_base, pushHom_fiber, Category.comp_id,
    Functor.map_comp] using w

/-- The input square used for a coefficient arrow in Construction 20.5.
Its naturality includes all input isomorphisms in the source coefficient. -/
@[simps]
def inputChange {a b : B} (s : a ⟶ b) :
    atInput G a ⟶ (G.map s.toLoc).toFunctor ⋙ atInput G b where
  app x := pushHom ((atInput G a).obj x) s
  naturality x y γ := by
    dsimp only [Functor.comp_map]
    rw [vertical_comp_push, push_comp_vertical]

/-- The given coefficient unit on inputs compares the canonical lift
over the identity to the identity in the joint category. -/
theorem inputChange_unit (a : B) (x : G.obj ⟨a⟩) :
    (inputChange G (𝟙 a)).app x ≫
      (atInput G a).map ((G.mapId ⟨a⟩).hom.toNatTrans.app x) =
        𝟙 ((atInput G a).obj x) := by
  rw [inputChange_app, push_comp_vertical]
  rfl

/-- The input coefficient compositor compares the lift over a composite
with the two successive lifts. These are the data needed for Construction 20.5. -/
theorem inputChange_comp {a b c : B} (s : a ⟶ b) (t : b ⟶ c) (x : G.obj ⟨a⟩) :
    (inputChange G (s ≫ t)).app x ≫
      (atInput G c).map ((G.mapComp s.toLoc t.toLoc).hom.toNatTrans.app x) =
    (inputChange G s).app x ≫ (inputChange G t).app ((G.map s.toLoc).toFunctor.obj x) := by
  rw [inputChange_app, push_comp_vertical]
  apply hom_ext
  · simp only [inputChange_app, Grothendieck.categoryStruct_comp_fiber, pushHom_base,
      pushHom_fiber, Functor.map_id, Category.id_comp, eqToHom_refl]
    exact (Category.comp_id _).symm
  · rfl

end SHIGURE.SolutionFamily
