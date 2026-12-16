import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgeStructure
import Formal.SHIGURE.Part1.PullbackComparison

/-! # Ordered input retyping through a chain of declaration inclusions -/

noncomputable section
namespace SHIGURE.SheafSupport
open AlgebraicGeometry CategoryTheory Opposite Copying DeclarationContext.Selected DeclFields SheafDecl SheafBridge

universe u
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} {B : Scheme.{u}}

variable {K L M : Type u} (f : K → L) (g : L → M)
  {Γ : List K} {Δ : List L} {Ω : List M}

/-- Formula for the map on sections, including the change of input list. -/
theorem atInputs_app (A : L → ZariskiSheaf B) (h : Γ.map f = Δ) (T : (Over B)ᵒᵖ)
    (x : (sheafTuple (A ∘ f) Γ).val.obj T) :
    (atInputs f A h).hom.val.app T x =
      (show Assignment (fun l => (A l).val.obj T) Δ from
        h ▸ Assignment.mapSorts (X := fun l => (A l).val.obj T) f x) := by
  subst Δ
  rfl

/-- Reindexing by equality reads positions by the corresponding renaming. -/
private theorem cast_pull {X : M → Type u} {R T : List M} (h : R = T) (x : Assignment X R) :
    (show Assignment X T from h ▸ x) = x.pull (Renaming.castContext h.symm) := by
  subst T
  rfl

/-- The direct map on positions coincides with the two successive maps. -/
theorem input_comp (A : M → ZariskiSheaf B) (a : Γ.map f = Δ) (b : Δ.map g = Ω)
    (c : Γ.map (g ∘ f) = Ω) :
    (atInputs f (A ∘ g) a).hom ≫ (atInputs g A b).hom = (atInputs (g ∘ f) A c).hom := by
  subst Δ
  cases b
  ext T x
  rw [atInputs_app (g ∘ f) A c T x, cast_pull]
  exact (Assignment.mapSorts_comp_pull (Y := fun l => (A l).val.obj T) f g x).symm

/-- In the larger context, first retyping and then reading a declaration
in its scope gives precisely the smaller context's reading. -/
theorem read_comp (A : M → ZariskiSheaf B) (a : Γ.map f = Δ) (b : Δ.map g = Ω)
    (c : Γ.map (g ∘ f) = Ω) :
    (atInputs g A b).hom ≫ (atInputs (g ∘ f) A c).inv = (atInputs f (A ∘ g) a).inv := by
  rw [← cancel_epi (atInputs f (A ∘ g) a).hom, ← Category.assoc, input_comp f g A a b c,
    Iso.hom_inv_id, Iso.hom_inv_id]

end SHIGURE.SheafSupport
