import Formal.SHIGURE.Part4.Ariadne.RepairData
import Mathlib.CategoryTheory.Groupoid

/-! # The groupoid of actual repairs in Definition 11.4

## Implementation notes

Use the vertical automorphisms of `Reident` directly as components.
Passing to the existence of a comparison would lose automorphisms of
a repair. The square on each edge composes by pasting and recovers
the conjugation formula by inversion at its source. Both repairs
already preserve the forbidden operations, so the construction needs
no additional fixation of the vertices of forbidden edges.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells V} {R : Selection p q X} {L : Layout K} {S : Set L.Candidate} {H : Frame K R}
  {A A' A'' : Repair H L S}

/-- Definition 11.4 API. The vertex components determine the entire reidentification. -/
@[ext] theorem Reident.ext {f g : Reident A A'} (h : ∀ x, f.app x = g.app x) :
    f = g := by
  obtain ⟨a, ha, sa⟩ := f
  obtain ⟨b, hb, sb⟩ := g
  have hab : a = b := funext h
  subst b
  rfl

/-- Definition 11.4. For an arbitrary family of vertical automorphisms,
the edge square is equivalent to the prescribed conjugation of actual operations. -/
theorem Reident.square_iff_conjugation (A A' : Repair H L S)
    (b : ∀ x, Vertical p (X x)) (e : Edge V) :
    A.op e ≫ arrow (b e.2.1) = arrow (b e.1) ≫ A'.op e ↔
      A'.op e = arrow ((b e.1)⁻¹) ≫ A.op e ≫ arrow (b e.2.1) := by
  change _ ↔ A'.op e = (b e.1).val.inv ≫ A.op e ≫ arrow (b e.2.1)
  rw [Iso.eq_inv_comp, eq_comm]

/-- Definition 11.4 API. Read the target operation from a reidentification. -/
theorem Reident.conjugation (f : Reident A A') (e : Edge V) :
    A'.op e = arrow ((f.app e.1)⁻¹) ≫ A.op e ≫ arrow (f.app e.2.1) :=
  (Reident.square_iff_conjugation A A' f.app e).mp (f.square e)

/-- Definition 11.4. Actual repairs and all their reidentifications form
the groupoid at the given scope. Multiplication follows function composition. -/
instance Repair.groupoid : Groupoid (Repair H L S) where
  Hom := Reident
  id A :=
    { app := fun _ => 1
      fixed := fun _ _ => rfl
      square := fun e => by
        change A.op e ≫ 𝟙 _ = 𝟙 _ ≫ A.op e
        rw [Category.comp_id, Category.id_comp] }
  comp f g :=
    { app := fun x => g.app x * f.app x
      fixed := fun x hx => by rw [g.fixed x hx, f.fixed x hx, one_mul]
      square := fun e => by
        rw [arrow_mul, arrow_mul, ← Category.assoc, f.square e, Category.assoc,
          g.square e, Category.assoc] }
  id_comp f := Reident.ext fun x => mul_one (f.app x)
  comp_id f := Reident.ext fun x => one_mul (f.app x)
  assoc f g h := Reident.ext fun x => (mul_assoc (h.app x) (g.app x) (f.app x)).symm
  inv {A A'} f :=
    { app := fun x => (f.app x)⁻¹
      fixed := fun x hx => by rw [f.fixed x hx, inv_one]
      square := fun e => by
        change A'.op e ≫ (f.app e.2.1).val.inv = (f.app e.1).val.inv ≫ A.op e
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact (f.square e).symm }
  inv_comp f := Reident.ext fun x => mul_inv_cancel (f.app x)
  comp_inv f := Reident.ext fun x => inv_mul_cancel (f.app x)

/-- Definition 11.4 API. The identity fixes every vertex. -/
@[simp] theorem Reident.id_app (A : Repair H L S) (x : V) :
    Reident.app (𝟙 A) x = 1 := rfl

/-- Definition 11.4 API. Evaluate a composite in the vertical group. -/
@[simp] theorem Reident.comp_app (f : A ⟶ A') (g : A' ⟶ A'') (x : V) :
    (f ≫ g).app x = g.app x * f.app x := rfl

/-- Definition 11.4 API. Evaluate the chosen groupoid inverse. -/
theorem Reident.inv_app (f : A ⟶ A') (x : V) :
    (Groupoid.inv f).app x = (f.app x)⁻¹ := rfl

/-- Definition 11.4 API. The categorical inverse has the same components. -/
@[simp] theorem Reident.iso_inv_app (f : A ⟶ A') (x : V) :
    (CategoryTheory.inv f).app x = (f.app x)⁻¹ := by
  rw [← Groupoid.inv_eq_inv, Reident.inv_app]

end SHIGURE.Ariadne
