import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Total
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-! # Solutions over a specified category of inputs

## Implementation notes

For Construction 20.5 the joint base can contain all pairs of a coefficient
and an input. An ordinary functor into it specifies the inputs for a given
coefficient. Restriction by pseudofunctor composition allows different categories
of inputs at different coefficients. Replacing the joint base by a product would
force a single category of inputs at all coefficients.
-/

universe b h v u d e

noncomputable section

namespace SHIGURE.SolutionFamily

open CategoryTheory CategoryTheory.Pseudofunctor

variable {U : Type b} [Category.{h} U] {I : Type d} [Category.{e} I]
  (F : Pseudofunctor (LocallyDiscrete U) Cat.{v,u}) (i : I ⥤ U)

/-- Restriction of the family of Construction 20.5 along a functor of inputs. -/
abbrev along := i.toPseudoFunctor.comp F

/-- The image of an equality of input comparisons acts by equality transport
on every solution. This accounts for the functor laws of the indexing functor. -/
private theorem map₂_app {a b : U} {s t : a ⟶ b} (e : s = t)
    (x : F.obj ⟨a⟩) :
    (F.map₂ (eqToHom (congrArg (fun k : a ⟶ b => k.toLoc) e))).toNatTrans.app x =
      eqToHom (congrArg (fun k : a ⟶ b => (F.map k.toLoc).toFunctor.obj x) e) := by
  subst t
  simp

/-- Forget the choice of coefficient and retain the solution and its arrow in
the joint category. The map on input arrows is `i.map` and the comparison in
the target fiber is unchanged. -/
@[simps!]
def includeAlong : Grothendieck (along F i) ⥤ Grothendieck F where
  obj x := ⟨i.obj x.base, x.fiber⟩
  map f := ⟨i.map f.base, f.fiber⟩
  map_id x := by
    apply hom_ext (i.map_id x.base)
    exact congrArg (fun k => k ≫ (F.mapId ⟨i.obj x.base⟩).hom.toNatTrans.app x.fiber)
      (map₂_app F (i.map_id x.base) x.fiber)
  map_comp {x y z} f g := by
    apply hom_ext (i.map_comp f.base g.base)
    rw [Grothendieck.categoryStruct_comp_fiber]
    change (_ ≫ _) ≫ _ = _
    rw [Category.assoc]
    exact congrArg (fun k => k ≫
      (F.mapComp (i.map f.base).toLoc (i.map g.base).toLoc).hom.toNatTrans.app x.fiber ≫
        (F.map (i.map g.base).toLoc).toFunctor.map f.fiber ≫ g.fiber)
      (map₂_app F (i.map_comp f.base g.base) x.fiber)

/-- The input arrow together with the joint comparison determines the
restricted comparison. Faithfulness of the indexing functor is unnecessary. -/
theorem along_hom_ext {x y : Grothendieck (along F i)} {f g : x ⟶ y}
    (base : f.base = g.base) (comparison : (includeAlong F i).map f = (includeAlong F i).map g) :
    f = g := by
  obtain ⟨s, f⟩ := f
  obtain ⟨t, g⟩ := g
  change s = t at base
  subst t
  have w := Grothendieck.Hom.congr comparison
  rw [eqToHom_refl, Category.id_comp] at w
  change f = g at w
  subst g
  rfl

/-- A solution family restricted to input isomorphisms over one coefficient
is a groupoid even when the joint base also has noninvertible arrows. -/
theorem along_isGroupoid [∀ a : U, IsGroupoid (F.obj ⟨a⟩)] [IsGroupoid I] :
    IsGroupoid (Grothendieck (along F i)) :=
  letI : ∀ a : I, IsGroupoid ((along F i).obj ⟨a⟩) := fun a =>
    inferInstanceAs (IsGroupoid (F.obj ⟨i.obj a⟩))
  total_isGroupoid

end SHIGURE.SolutionFamily
