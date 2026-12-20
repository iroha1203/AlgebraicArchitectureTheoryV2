import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Total
import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Transport
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-! # The strict fiber of the solution projection

## Implementation notes

A varying rule supplies an isomorphism from transport along the identity to
the identity functor. Inserting it before each comparison identifies the original
arrows with exactly the vertical arrows. Insisting on a strictly unital action
would exclude the presentations with coherent comparison words in Chapter 8.
The identification is bijective on objects and on each hom set.
-/

universe b h v u

noncomputable section

namespace SHIGURE.SolutionFamily

open CategoryTheory CategoryTheory.Pseudofunctor

variable {U : Type b} [Category.{h} U]
  (F : Pseudofunctor (LocallyDiscrete U) Cat.{v,u}) (a : U)

/-- Construction 20.5, the input-wise solution with its given input made explicit.
Its maps insert the comparison for transport along the identity. -/
@[simps]
def atInput : F.obj ⟨a⟩ ⥤ Grothendieck F where
  obj x := ⟨a, x⟩
  map {x y} f := ⟨𝟙 a, (F.mapId ⟨a⟩).hom.toNatTrans.app x ≫ f⟩
  map_id x := by
    apply hom_ext <;> simp
  map_comp {x y z} f g := by
    let t : (⟨a, x⟩ : Grothendieck F) ⟶ ⟨a, y⟩ :=
      ⟨𝟙 a, (F.mapId ⟨a⟩).hom.toNatTrans.app x ≫ f⟩
    apply hom_ext (Category.comp_id (𝟙 a)).symm
    have w := Grothendieck.Hom.congr (Category.comp_id t).symm
    simpa only [t, Grothendieck.categoryStruct_comp_fiber,
      Grothendieck.categoryStruct_id_fiber, Category.assoc] using
        congrArg (fun k => k ≫ g) w

/-- The actual functor from the original category to the strict fiber in 20.5.
Its image in the total category is `atInput`. -/
def vertical : F.obj ⟨a⟩ ⥤ (Grothendieck.forget F).Fiber a :=
  Functor.Fiber.inducedFunctor (F := atInput F a) rfl

/-- Construction 20.5, every object with projection equal to the input comes from
precisely one original solution. No isomorphism classes are taken. -/
def verticalObjects : F.obj ⟨a⟩ ≃ (Grothendieck.forget F).Fiber a where
  toFun := (vertical F a).obj
  invFun := by
    rintro ⟨⟨b, x⟩, e⟩
    change b = a at e
    subst b
    exact x
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨b, x⟩, e⟩
    change b = a at e
    subst b
    rfl

/-- In the strict fiber, every comparison is based at the identity. -/
theorem vertical_base {x y : F.obj ⟨a⟩}
    (f : (vertical F a).obj x ⟶ (vertical F a).obj y) :
    𝟙 a = f.val.base :=
  letI := f.property
  IsHomLift.eq_of_isHomLift (Grothendieck.forget F)
    (a := (⟨a, x⟩ : Grothendieck F)) (b := ⟨a, y⟩) (𝟙 a) f.val

/-- Construction 20.5, the inverse on vertical hom sets removes the unit
comparison and thus recovers the entire original comparison. -/
def verticalFullyFaithful : (vertical F a).FullyFaithful where
  preimage {x y} f :=
    (F.mapId ⟨a⟩).inv.toNatTrans.app x ≫
      eqToHom (congrArg (fun τ : a ⟶ a => (F.map τ.toLoc).toFunctor.obj x)
        (vertical_base F a f)) ≫ f.val.fiber
  map_preimage {x y} f := by
    apply Subtype.ext
    apply hom_ext (vertical_base F a f)
    exact ((Cat.Hom.toNatIso (F.mapId ⟨a⟩)).app x).hom_inv_id_assoc _
  preimage_map {x y} f := by
    rw [eqToHom_refl, Category.id_comp]
    exact ((Cat.Hom.toNatIso (F.mapId ⟨a⟩)).app x).inv_hom_id_assoc _

/-- Construction 20.5, the category of solutions at the input identifies with
the strict fiber by a functor bijective on objects and on every hom set. -/
def verticalEquivalence : F.obj ⟨a⟩ ≌ (Grothendieck.forget F).Fiber a :=
  transportEquivalence (vertical F a) (verticalFullyFaithful F a)
    (verticalObjects F a).symm
    (fun x => eqToIso ((verticalObjects F a).apply_symm_apply x).symm)

end SHIGURE.SolutionFamily
