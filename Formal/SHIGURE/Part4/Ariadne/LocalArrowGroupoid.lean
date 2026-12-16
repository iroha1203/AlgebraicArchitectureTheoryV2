import Formal.SHIGURE.Part4.Ariadne.LocalArrowData
import Mathlib.CategoryTheory.Groupoid

/-! # The groupoid of local repairs in Theorem 11.6

## Implementation notes

The arrows retain the vertical automorphisms of Definition 11.4 at every
vertex of the closed piece. Replacing these families by existence proofs
would lose the choices of comparison on overlaps. Pasting the edge squares
composes the families without extending them to omitted vertices.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver Piece
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U : Closed K} {H : Frame K R}
  {A A' A'' : LocalRepair H P U}

/-- Theorem 11.6 API. Equality of local reidentifications can be checked
on the retained vertices, including isolated ones. -/
@[ext] theorem LocalReident.ext {f g : LocalReident A A'} (h : ∀ x, f.app x = g.app x) :
    f = g := by
  obtain ⟨a, ha, sa⟩ := f
  obtain ⟨b, hb, sb⟩ := g
  have hab : a = b := funext h
  subst b
  rfl

/-- Theorem 11.6 API. A retained edge square gives the conjugation
formula of Definition 11.4 for the two actual operations. -/
theorem LocalReident.conjugation (f : LocalReident A A') (e : U.edges) :
    A'.op e.val = arrow ((f.app (U.src e))⁻¹) ≫ A.op e.val ≫ arrow (f.app (U.dst e)) := by
  change A'.op e.val = (f.app (U.src e)).val.inv ≫ A.op e.val ≫ arrow (f.app (U.dst e))
  rw [Iso.eq_inv_comp]
  exact (f.square e).symm

/-- Theorem 11.6. On each closed piece at full permission, local repairs
form a groupoid under vertexwise composition of reidentifications. -/
instance LocalRepair.groupoid : Groupoid (LocalRepair H P U) where
  Hom := LocalReident
  id A :=
    { app := fun _ => 1
      fixed := fun _ _ => rfl
      square := fun e => by
        change A.op e.val ≫ 𝟙 _ = 𝟙 _ ≫ A.op e.val
        rw [Category.comp_id, Category.id_comp] }
  comp f g :=
    { app := fun x => g.app x * f.app x
      fixed := fun x hx => by rw [g.fixed x hx, f.fixed x hx, one_mul]
      square := fun e => by
        rw [arrow_mul, arrow_mul, ← Category.assoc, f.square e, Category.assoc,
          g.square e, Category.assoc] }
  id_comp f := LocalReident.ext fun x => mul_one (f.app x)
  comp_id f := LocalReident.ext fun x => one_mul (f.app x)
  assoc f g h := LocalReident.ext fun x => (mul_assoc (h.app x) (g.app x) (f.app x)).symm
  inv {A A'} f :=
    { app := fun x => (f.app x)⁻¹
      fixed := fun x hx => by rw [f.fixed x hx, inv_one]
      square := fun e => by
        change A'.op e.val ≫ (f.app (U.dst e)).val.inv =
          (f.app (U.src e)).val.inv ≫ A.op e.val
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact (f.square e).symm }
  inv_comp f := LocalReident.ext fun x => mul_inv_cancel (f.app x)
  comp_inv f := LocalReident.ext fun x => inv_mul_cancel (f.app x)

/-- Theorem 11.6 API. Simplify each identity component to the vertical unit. -/
@[simp] theorem LocalReident.id_app (A : LocalRepair H P U) (x : U.vertices) :
    LocalReident.app (𝟙 A) x = 1 := rfl

/-- Theorem 11.6 API. Simplify a composite component to a vertical product
in function composition order. -/
@[simp] theorem LocalReident.comp_app (f : A ⟶ A') (g : A' ⟶ A'') (x : U.vertices) :
    (f ≫ g).app x = g.app x * f.app x := rfl

/-- Theorem 11.6 API. Evaluate the chosen groupoid inverse at a retained vertex. -/
theorem LocalReident.inv_app (f : A ⟶ A') (x : U.vertices) :
    (Groupoid.inv f).app x = (f.app x)⁻¹ := rfl

/-- Theorem 11.6 API. Simplify a categorical inverse component to a vertical inverse. -/
@[simp] theorem LocalReident.iso_inv_app (f : A ⟶ A') (x : U.vertices) :
    (CategoryTheory.inv f).app x = (f.app x)⁻¹ := by
  rw [← Groupoid.inv_eq_inv, LocalReident.inv_app]

end SHIGURE.Ariadne
