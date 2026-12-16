import Formal.SHIGURE.Part4.Ariadne.RepairEquation
import Mathlib.CategoryTheory.Groupoid

/-! # The solution groupoid in Theorem 11.5

## Implementation notes

Use the vertex cochains of (11.4) as the labels of arrows. Recording
only their differentials would identify distinct automorphisms in
(11.5). The subgroup condition on a label ensures that translation
preserves the forbidden edges, and Lemma 11.3 preserves the face equation.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells V} {R : Selection p q X} {L : Layout K} {S : Set L.Candidate} {H : Frame K R}
  {A A' A'' : Solution H L S}

/-- Theorem 11.5 API. The vertex cochain determines a translation with given endpoints. -/
@[ext]
theorem Translation.ext {f g : Translation A A'} (h : f.b = g.b) : f = g := by
  obtain ⟨b, hb⟩ := f
  obtain ⟨c, hc⟩ := g
  change b = c at h
  subst c
  rfl

/-- Theorem 11.5. Translation arrows compose by adding their vertex cochains. -/
instance Solution.groupoid : Groupoid (Solution H L S) where
  Hom := Translation
  id _ := ⟨0, by rw [map_zero, add_zero]⟩
  comp f g := ⟨f.b + g.b, by rw [g.target, f.target, map_add, add_assoc]⟩
  id_comp f := Translation.ext (zero_add f.b)
  comp_id f := Translation.ext (add_zero f.b)
  assoc f g k := Translation.ext (add_assoc f.b g.b k.b)
  inv f := ⟨-f.b, by rw [f.target, map_neg, add_assoc, add_neg_cancel, add_zero]⟩
  inv_comp f := Translation.ext (neg_add_cancel f.b)
  comp_inv f := Translation.ext (add_neg_cancel f.b)

/-- Translation API. Reduce the identity label to zero. -/
@[simp]
theorem Translation.id_b (A : Solution H L S) : Translation.b (𝟙 A) = 0 := rfl

/-- Translation API. Reduce a composite label to the sum in traversal order. -/
@[simp]
theorem Translation.comp_b (f : A ⟶ A') (g : A' ⟶ A'') :
    (f ≫ g).b = f.b + g.b := rfl

/-- Translation API. The chosen groupoid inverse negates the label. -/
theorem Translation.inv_b (f : A ⟶ A') : (Groupoid.inv f).b = -f.b := rfl

/-- Translation API. Reduce the categorical inverse label to its additive inverse. -/
@[simp]
theorem Translation.category_inv_b (f : A ⟶ A') : (CategoryTheory.inv f).b = -f.b := by
  rw [← Groupoid.inv_eq_inv, Translation.inv_b]

/-- Theorem 11.5. Every vertex cochain allowed by (11.4) gives a new solution. -/
def Solution.translate (A : Solution H L S) (b : L.C0 R S) : Solution H L S where
  h := A.h + L.d0 R S b
  equation := by
    change R.d1 K (A.h.val + R.d0 b.val) = -H.delta
    rw [map_add, H.d1_d0, add_zero, A.equation]

/-- Theorem 11.5 API. Reduce the translated edge cochain to the prescribed sum. -/
@[simp]
theorem Solution.translate_h (A : Solution H L S) (b : L.C0 R S) :
    (A.translate b).h = A.h + L.d0 R S b := rfl

/-- Theorem 11.5. The arrow to the translated solution retains the chosen cochain. -/
def Solution.move (A : Solution H L S) (b : L.C0 R S) : A ⟶ A.translate b :=
  ⟨b, rfl⟩

/-- Theorem 11.5 API. Reduce the label of the constructed arrow to its input. -/
@[simp]
theorem Solution.move_b (A : Solution H L S) (b : L.C0 R S) : (A.move b).b = b := rfl

end SHIGURE.Ariadne
