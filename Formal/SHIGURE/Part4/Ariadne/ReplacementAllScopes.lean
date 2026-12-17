import Formal.SHIGURE.Part4.Ariadne.ReplacementAllOver

/-! # Obtaining comparisons of scoped pieces in Corollary 11.25 -/

noncomputable section
namespace SHIGURE.Ariadne.Replacement
open CategoryTheory StrictPair
universe u v w t a b c d i j l m
variable {I : Type u} [Groupoid.{v} I] {J : Type w} [Groupoid.{t} J]
  {B : Type a} [Groupoid.{b} B] {D : Type c} [Groupoid.{d} D]
  (β : I ⥤ B) (γ : J ⥤ B) (P : Set I) (Q : Set J)

/-- An exterior kept fixed supplies the second comparison of Corollary 11.25. -/
def unchanged : Over β β P P where
  F := 𝟭 _
  G := 𝟭 _
  hF := rfl
  hG := rfl
  η := Iso.refl _
  ε := Iso.refl _
  hη x := β.map_id x
  hε x := β.map_id x
  pF _ h := h
  pG _ h := h

/-- When the comparison preserves the candidate values, both permission
conditions follow simultaneously for every scope as in Theorem 11.9. -/
def scopedOver {E : Type i} {A : E → Type j} [∀ d, Zero (A d)]
    (e : Over β γ Set.univ Set.univ) (z : ∀ d, I → A d) (z' : ∀ d, J → A d)
    (fz : ∀ d x, z' d (e.F.obj x) = z d x)
    (gz : ∀ d x, z d (e.G.obj x) = z' d x) (S : Set E) :
    Over β γ (StrictPair.allowed z S) (StrictPair.allowed z' S) :=
  ⟨e.F, e.G, e.hF, e.hG, e.η, e.ε, e.hη, e.hε,
    StrictPair.restrict e.F z z' fz S, StrictPair.restrict e.G z' z gz S⟩

end SHIGURE.Ariadne.Replacement
