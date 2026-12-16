import Formal.SHIGURE.Part4.DoubleDescent.ManyAxesResidual

/-! # Transport of the remaining descent equations in Theorem 10.6

## Implementation notes

View the vertical transition as a morphism between horizontal data.
Conjugating it by the two restrictions of a horizontal isomorphism
retains the four exchange comparisons in (10.1). The vertical equation
identifies the resulting morphism on local objects.
-/

noncomputable section
namespace SHIGURE.Transition
open CategoryTheory
universe w u v a b c d e f g h l m
variable {C : Type u} [Category.{v} C]

/-- Equation (10.1) is preserved by a local isomorphism commuting with both transitions. -/
theorem Grid.mixed_transport {D : Type a} [Category.{b} D]
    {E : Type c} [Category.{d} E] {H : Type e} [Category.{f} H]
    (K : Grid C D E H) {X Y : C} (e : X ≅ Y)
    (θ : K.p.obj X ≅ K.q.obj X) (η : K.r.obj X ≅ K.s.obj X)
    (θ' : K.p.obj Y ≅ K.q.obj Y) (η' : K.r.obj Y ≅ K.s.obj Y)
    (hor : K.p.map e.hom ≫ θ'.hom = θ.hom ≫ K.q.map e.hom)
    (ver : K.r.map e.hom ≫ η'.hom = η.hom ≫ K.s.map e.hom)
    (m : K.Mixed θ η) : K.Mixed θ' η' := by
  let A : K.Double := ⟨X, θ, η, m⟩
  let B : Data K.p K.q := ⟨Y, θ'⟩
  let i : K.horizontal.obj A ≅ B := isoMk e hor
  let t := K.left.apply.map i.inv ≫ (K.lift A).hom ≫ K.right.apply.map i.hom
  have ht : K.r.map e.inv ≫ η.hom ≫ K.s.map e.hom = η'.hom := by
    rw [← ver, Iso.map_inv_hom_id_assoc]
  unfold Grid.Mixed
  rw [← ht]
  exact t.comm

namespace Residual
variable {I : Type w} {E : I → Type c} [∀ i, Category.{d} (E i)]
  {r s : ∀ i, C ⥤ E i}
  {J : ∀ i j : I, i ≠ j → Type g}
  [∀ i j ne, Category.{h} (J i j ne)]
  (V : ∀ i, ObjectProperty (Data (r i) (s i)))
  (W : ∀ i j (h : i ≠ j), Face (r i) (s i) (r j) (s j) (J i j h))

/-- Transport all remaining equations using one-direction invariance and the
two component squares of the same local isomorphism for each mixed face. -/
theorem transport
    (h : ∀ i, ∀ {X Y : Data (r i) (s i)}, (X ≅ Y) → V i X → V i Y)
    {X Y : Raw r s} (e : X ≅ Y) : valid V W X → valid V W Y := by
  intro hX
  refine ⟨fun i => h i ((component r s i).mapIso e) (hX.1 i), ?_⟩
  intro i j ne
  exact (W i j ne).grid.mixed_transport ((forget _ _).mapIso e)
    (Pi.isoApp X.iso i) (Pi.isoApp X.iso j) (Pi.isoApp Y.iso i) (Pi.isoApp Y.iso j)
    (congrFun e.hom.comm i) (congrFun e.hom.comm j) (hX.2 i j ne)

end Residual
end SHIGURE.Transition
