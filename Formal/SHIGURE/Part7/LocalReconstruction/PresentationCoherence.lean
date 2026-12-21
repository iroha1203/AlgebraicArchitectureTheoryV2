import Mathlib.CategoryTheory.Whiskering

/-! # Coherence across two presentations of scalar extension (Theorem 22.2a)

## Implementation notes

The formal sums modulo the table relations and the tensor products generally
give different functors. A natural isomorphism identifies their values. We
use its comparison square at each pair of maps to carry both unit laws and
the three-map law to the new presentation. This argument works before
passing to tables and does not need an equality of functors or choices of
bases. Cancellation is at the direct change, so all intermediate changes
can have their own presentation.
-/

namespace SHIGURE.Reconstruction.PresentationCoherence

open CategoryTheory

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  {F F' : A ⥤ B} {G G' : B ⥤ C} {H H' : C ⥤ D}
  {P P' : A ⥤ C} {Q Q' : B ⥤ D} {T T' : A ⥤ D}

/-- The two-step comparison square on a single object. -/
theorem component (f : F' ≅ F) (g : G' ≅ G) (p : P' ≅ P)
    {α : F ⋙ G ≅ P} {α' : F' ⋙ G' ≅ P'}
    (e : α' ≪≫ p = Functor.isoWhiskerRight f G' ≪≫ Functor.isoWhiskerLeft F g ≪≫ α)
    (X : A) :
    α'.hom.app X ≫ p.hom.app X =
      G'.map (f.hom.app X) ≫ g.hom.app (F.obj X) ≫ α.hom.app X :=
  congrArg (fun z => z.hom.app X) e

/-- The unit at the source descends along the comparison square. -/
theorem unit_first {I I' : A ⥤ A} (i : I' ≅ I) (f : F' ≅ F) (u : I ≅ 𝟭 A)
    {α : I ⋙ F ≅ F} {α' : I' ⋙ F' ≅ F'}
    (e : α' ≪≫ f = Functor.isoWhiskerRight i F' ≪≫ Functor.isoWhiskerLeft I f ≪≫ α)
    (h : ∀ X, α.hom.app X = F.map (u.hom.app X)) (X : A) :
    α'.hom.app X = F'.map ((i ≪≫ u).hom.app X) := by
  apply (cancel_mono (f.hom.app X)).mp
  rw [component i f f e, h, ← f.hom.naturality, ← Category.assoc, ← F'.map_comp]
  rfl

/-- The unit at the target descends along the comparison square. -/
theorem unit_second {I I' : B ⥤ B} (f : F' ≅ F) (i : I' ≅ I) (u : I ≅ 𝟭 B)
    {α : F ⋙ I ≅ F} {α' : F' ⋙ I' ≅ F'}
    (e : α' ≪≫ f = Functor.isoWhiskerRight f I' ≪≫ Functor.isoWhiskerLeft F i ≪≫ α)
    (h : ∀ X, α.hom.app X = u.hom.app (F.obj X)) (X : A) :
    α'.hom.app X = (i ≪≫ u).hom.app (F'.obj X) := by
  apply (cancel_mono (f.hom.app X)).mp
  rw [component f i f e, h]
  exact (i ≪≫ u).hom.naturality (f.hom.app X)

/-- It suffices to check the three-map law in the original presentation.
The square for each of the four binary comparisons transports the full law. -/
theorem tower_three (f : F' ≅ F) (g : G' ≅ G) (h : H' ≅ H)
    (p : P' ≅ P) (q : Q' ≅ Q) (t : T' ≅ T)
    {α : F ⋙ G ≅ P} {β : P ⋙ H ≅ T} {γ : G ⋙ H ≅ Q} {δ : F ⋙ Q ≅ T}
    {α' : F' ⋙ G' ≅ P'} {β' : P' ⋙ H' ≅ T'} {γ' : G' ⋙ H' ≅ Q'} {δ' : F' ⋙ Q' ≅ T'}
    (e₁ : α' ≪≫ p = Functor.isoWhiskerRight f G' ≪≫ Functor.isoWhiskerLeft F g ≪≫ α)
    (e₂ : β' ≪≫ t = Functor.isoWhiskerRight p H' ≪≫ Functor.isoWhiskerLeft P h ≪≫ β)
    (e₃ : γ' ≪≫ q = Functor.isoWhiskerRight g H' ≪≫ Functor.isoWhiskerLeft G h ≪≫ γ)
    (e₄ : δ' ≪≫ t = Functor.isoWhiskerRight f Q' ≪≫ Functor.isoWhiskerLeft F q ≪≫ δ)
    (coh : ∀ X, H.map (α.hom.app X) ≫ β.hom.app X = γ.hom.app (F.obj X) ≫ δ.hom.app X)
    (X : A) :
    H'.map (α'.hom.app X) ≫ β'.hom.app X = γ'.hom.app (F'.obj X) ≫ δ'.hom.app X := by
  apply (cancel_mono (t.hom.app X)).mp
  rw [Category.assoc, Category.assoc, component p h t e₂, component f q t e₄]
  rw [← Category.assoc, ← H'.map_comp, component f g p e₁, H'.map_comp, H'.map_comp]
  rw [Category.assoc, Category.assoc, h.hom.naturality_assoc, coh]
  have nat : H'.map (G'.map (f.hom.app X)) ≫ γ'.hom.app (F.obj X) =
      γ'.hom.app (F'.obj X) ≫ Q'.map (f.hom.app X) :=
    γ'.hom.naturality (f.hom.app X)
  rw [← Category.assoc (γ'.hom.app _), ← nat]
  rw [Category.assoc _ (γ'.hom.app _), ← Category.assoc (γ'.hom.app _), component g h q e₃]
  simp only [Category.assoc]

end SHIGURE.Reconstruction.PresentationCoherence
