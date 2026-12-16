import Formal.SHIGURE.Part4.Ariadne.ChangeAffine

/-! # The affine solution groupoid after a reference change in Theorem 11.5

## Implementation notes

Keep the full vertex cochain from (11.4) on each arrow. Its differential
alone would lose the automorphisms in (11.5). Invariance of the vertex
differential lets us check translations against the original subgroup
even when the shift changes the reference on a forbidden or fixed edge.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells V} {R : Selection p q X} {L : Layout K} {S : Set L.Candidate} {H : Frame K R}
  {a : R.C1} {A A' A'' : Anchored H L S a}

/-- With endpoints fixed, the vertex label determines the affine arrow of Theorem 11.5. -/
@[ext]
theorem AnchoredHom.ext {f g : AnchoredHom A A'} (h : f.b = g.b) : f = g := by
  obtain ⟨b, hb⟩ := f
  obtain ⟨c, hc⟩ := g
  change b = c at h
  subst c
  rfl

/-- Theorem 11.5 API. Compute the displacement using the original differential. -/
theorem AnchoredHom.target_d0 (f : AnchoredHom A A') :
    A'.h = A.h + R.d0 f.b.val := by
  rw [f.target, R.rebase_d0]

/-- The affine arrows of Theorem 11.5 compose by adding their labels in traversal order. -/
instance Anchored.groupoid : Groupoid (Anchored H L S a) where
  Hom := AnchoredHom
  id _ := ⟨0, by
    rw [R.rebase_d0, show (0 : L.C0 R S).val = 0 from rfl, map_zero, add_zero]⟩
  comp f g := ⟨f.b + g.b, by
    rw [g.target_d0, f.target_d0, R.rebase_d0, show (f.b + g.b).val = f.b.val + g.b.val from rfl,
      map_add, add_assoc]⟩
  id_comp f := AnchoredHom.ext (zero_add f.b)
  comp_id f := AnchoredHom.ext (add_zero f.b)
  assoc f g k := AnchoredHom.ext (add_assoc f.b g.b k.b)
  inv f := ⟨-f.b, by
    rw [f.target_d0, R.rebase_d0, show (-f.b).val = -f.b.val from rfl, map_neg, add_assoc,
      add_neg_cancel, add_zero]⟩
  inv_comp f := AnchoredHom.ext (neg_add_cancel f.b)
  comp_inv f := AnchoredHom.ext (add_neg_cancel f.b)

/-- Affine arrow API. Reduce the identity label to zero. -/
@[simp]
theorem AnchoredHom.id_b (A : Anchored H L S a) : AnchoredHom.b (𝟙 A) = 0 := rfl

/-- Affine arrow API. Reduce the composite label to the sum of the two labels. -/
@[simp]
theorem AnchoredHom.comp_b (f : A ⟶ A') (g : A' ⟶ A'') :
    (f ≫ g).b = f.b + g.b := rfl

/-- Affine arrow API. The groupoid inverse negates the vertex cochain. -/
theorem AnchoredHom.inv_b (f : A ⟶ A') : (Groupoid.inv f).b = -f.b := rfl

/-- Affine arrow API. Reduce the categorical inverse label to the additive inverse. -/
@[simp]
theorem AnchoredHom.category_inv_b (f : A ⟶ A') : (CategoryTheory.inv f).b = -f.b := by
  rw [← Groupoid.inv_eq_inv, AnchoredHom.inv_b]

/-- Affine arrow API. Transport along equality contributes zero to a composite label. -/
theorem AnchoredHom.eqToHom_b (e : A = A') : AnchoredHom.b (eqToHom e) = 0 := by
  cases e
  rfl

/-- Every label allowed by (11.4) preserves the face equation and both affine constraints. -/
def Anchored.translate (A : Anchored H L S a) (b : L.C0 R S) : Anchored H L S a where
  h := A.h + R.d0 b.val
  equation := by
    rw [R.rebase_d1, map_add, H.d1_d0, add_zero]
    exact (R.rebase_d1 a K A.h).symm.trans A.equation
  fixed e he := by
    have z : R.d0 b.val e = 0 :=
      congrFun (show L.P.cut1 R (R.d0 b.val) = 0 from (L.d0 R S b).property.1) ⟨e, he⟩
    rw [Pi.add_apply, z, add_zero, A.fixed e he]
  forbidden e he := by
    have z : R.d0 b.val e.val = 0 := (L.d0 R S b).property.2 e he
    rw [Pi.add_apply, z, add_zero, A.forbidden e he]

/-- Affine translation API. Reduce the new coordinate to the sum in Theorem 11.5. -/
@[simp]
theorem Anchored.translate_h (A : Anchored H L S a) (b : L.C0 R S) :
    (A.translate b).h = A.h + R.d0 b.val := rfl

/-- Theorem 11.5. The chosen translation is realized using the changed reference. -/
def Anchored.move (A : Anchored H L S a) (b : L.C0 R S) : A ⟶ A.translate b :=
  ⟨b, by rw [Anchored.translate_h, R.rebase_d0]⟩

/-- Affine translation API. Reduce the constructed arrow's label to the input cochain. -/
@[simp]
theorem Anchored.move_b (A : Anchored H L S a) (b : L.C0 R S) : (A.move b).b = b := rfl

end SHIGURE.Ariadne
