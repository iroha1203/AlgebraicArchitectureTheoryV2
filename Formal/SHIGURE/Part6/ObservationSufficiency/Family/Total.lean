import Mathlib.CategoryTheory.Bicategory.Grothendieck
import Mathlib.CategoryTheory.Groupoid

/-! # Transport over input and coefficient arrows

## Implementation notes

For Construction 20.5 the identity and composition comparisons of changing records
need not be identities. We use mathlib's Grothendieck category of a pseudofunctor,
which inserts these comparisons in every composite. The base may include coefficient
changes, so only the fiber arrows are assumed invertible here. A lift factors a
comparison by undoing just the transported fiber arrow and the compositor. This also
gives inverses above input isomorphisms without inverting a coefficient map.
-/

universe b h v u

noncomputable section

namespace SHIGURE.SolutionFamily

open CategoryTheory CategoryTheory.Pseudofunctor

variable {U : Type b} [Category.{h} U]
  {F : Pseudofunctor (LocallyDiscrete U) Cat.{v,u}}

/-- Construction 20.5, push a solution along the specified base arrow. -/
@[simps]
def push (x : Grothendieck F) {a : U} (τ : x.base ⟶ a) : Grothendieck F :=
  ⟨a, (F.map τ.toLoc).toFunctor.obj x.fiber⟩

/-- Construction 20.5, the comparison with identity second component. -/
@[simps]
def pushHom (x : Grothendieck F) {a : U} (τ : x.base ⟶ a) : x ⟶ push x τ :=
  ⟨τ, 𝟙 _⟩

variable {x y z : Grothendieck F}

/-- API for comparing dependent second components, moving the right side
along the equality of input arrows. -/
theorem hom_ext {f g : x ⟶ y} (e : f.base = g.base)
    (w : f.fiber = eqToHom (congrArg
      (fun τ : x.base ⟶ y.base => (F.map τ.toLoc).toFunctor.obj x.fiber) e) ≫ g.fiber) :
    f = g := by
  apply Grothendieck.Hom.ext _ _ e
  rw [w, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

variable [∀ a : U, IsGroupoid (F.obj ⟨a⟩)]

/-- First two factors in the second component of a composite. These form
an isomorphism in the target fiber even along a noninvertible coefficient map. -/
private def prefixIso (f : x ⟶ y) {a : U} (σ : y.base ⟶ a) :
    (F.map (f.base ≫ σ).toLoc).toFunctor.obj x.fiber ≅
      (F.map σ.toLoc).toFunctor.obj y.fiber :=
  (Cat.Hom.toNatIso (F.mapComp f.base.toLoc σ.toLoc)).app x.fiber ≪≫
    (F.map σ.toLoc).toFunctor.mapIso (asIso f.fiber)

/-- Factor a comparison over a given factorization of its base arrow.
The target fiber contains every component of this formula. -/
def factor (f : x ⟶ y) (g : x ⟶ z) (σ : y.base ⟶ z.base)
    (e : f.base ≫ σ = g.base) : y ⟶ z :=
  ⟨σ, (prefixIso f σ).inv ≫ eqToHom (congrArg
      (fun τ : x.base ⟶ z.base => (F.map τ.toLoc).toFunctor.obj x.fiber) e) ≫ g.fiber⟩

/-- The factor is over the requested arrow, including for changes of coefficients. -/
theorem factor_base (f : x ⟶ y) (g : x ⟶ z) (σ : y.base ⟶ z.base)
    (e : f.base ≫ σ = g.base) : (factor f g σ e).base = σ := rfl

/-- Construction 20.5, the factor fills the triangle in the total category. -/
theorem comp_factor (f : x ⟶ y) (g : x ⟶ z) (σ : y.base ⟶ z.base)
    (e : f.base ≫ σ = g.base) : f ≫ factor f g σ e = g := by
  apply hom_ext e
  rw [Grothendieck.categoryStruct_comp_fiber, ← Category.assoc]
  exact (prefixIso f σ).hom_inv_id_assoc _

/-- Uniqueness above a prescribed arrow. This is the cancellation used to
transport comparisons along noninvertible coefficient maps in Construction 20.5. -/
theorem cancel_over (f : x ⟶ y) {g k : y ⟶ z} (e : g.base = k.base)
    (w : f ≫ g = f ≫ k) : g = k := by
  obtain ⟨σ, g⟩ := g
  obtain ⟨τ, k⟩ := k
  change σ = τ at e
  subst τ
  have t := Grothendieck.Hom.congr w
  rw [eqToHom_refl, Category.id_comp, Grothendieck.categoryStruct_comp_fiber,
    Grothendieck.categoryStruct_comp_fiber, ← Category.assoc, ← Category.assoc] at t
  have h : g = k := (cancel_epi (prefixIso f σ).hom).mp t
  subst k
  rfl

/-- Every comparison over an input isomorphism in Construction 20.5 is
invertible, with the inverse obtained by factoring the identity. -/
theorem isIso_of_base (f : x ⟶ y) [IsIso f.base] : IsIso f := by
  let g : y ⟶ x := factor f (𝟙 x) (inv f.base) (IsIso.hom_inv_id f.base)
  have fg : f ≫ g = 𝟙 x := comp_factor _ _ _ _
  refine ⟨⟨g, fg, cancel_over f (IsIso.inv_hom_id f.base) ?_⟩⟩
  rw [← Category.assoc, fg, Category.id_comp, Category.comp_id]

/-- Construction 20.5, the transport comparison is an isomorphism above
any marked input, with the stipulated identity second component. -/
@[simps! hom]
def pushIso (x : Grothendieck F) {a : U} (τ : x.base ≅ a) : x ≅ push x τ.hom :=
  letI : IsIso (pushHom x τ.hom).base := τ.isIso_hom
  letI := isIso_of_base (pushHom x τ.hom)
  asIso (pushHom x τ.hom)

/-- Construction 20.5, in a groupoid of inputs the entire family is a
groupoid. The base can have arbitrary isotropy. -/
theorem total_isGroupoid [IsGroupoid U] : IsGroupoid (Grothendieck F) where
  all_isIso f := isIso_of_base f

end SHIGURE.SolutionFamily
