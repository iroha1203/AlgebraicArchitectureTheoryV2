import Formal.SHIGURE.Part4.Ariadne.ReplacementAllSwap

/-! # Strict identifications of pieces over shared declarations in Corollary 11.25 -/

noncomputable section
namespace SHIGURE.Ariadne.Replacement
open CategoryTheory StrictPair
universe u v w t a b c d i j l m
variable {I : Type u} [Groupoid.{v} I] {J : Type w} [Groupoid.{t} J]
  {B : Type a} [Groupoid.{b} B] {D : Type c} [Groupoid.{d} D]
  (β : I ⥤ B) (γ : J ⥤ B) (P : Set I) (Q : Set J)

/-- The input of Theorem 11.9 before taking any pullback, with the
two permission tests on the piece. This allows different index types
for the original candidates, including those absent on the piece. -/
structure Over (β : I ⥤ B) (β' : J ⥤ B) (P : Set I) (P' : Set J) where
  /-- Replacement on the piece. -/
  F : I ⥤ J
  /-- Recovery on the piece. -/
  G : J ⥤ I
  /-- Forward preservation of every shared value and arrow. -/
  hF : F ⋙ β' = β
  /-- Reverse preservation of every shared value and arrow. -/
  hG : G ⋙ β = β'
  /-- Unit before imposing permissions. -/
  η : 𝟭 I ≅ F ⋙ G
  /-- Counit before imposing permissions. -/
  ε : G ⋙ F ≅ 𝟭 J
  /-- The unit is the shared identity. -/
  hη : ∀ x, β.map (η.hom.app x) =
    eqToHom ((Functor.congr_obj hG (F.obj x)).trans (Functor.congr_obj hF x)).symm
  /-- The counit is the shared identity. -/
  hε : ∀ x, β'.map (ε.hom.app x) =
    eqToHom ((Functor.congr_obj hF (G.obj x)).trans (Functor.congr_obj hG x))
  /-- The forward functor respects permissions on this piece. -/
  pF : ∀ x ∈ P, F.obj x ∈ P'
  /-- The inverse functor respects permissions on this piece. -/
  pG : ∀ x ∈ P', G.obj x ∈ P

variable {I' : Type i} [Groupoid.{j} I'] {J' : Type l} [Groupoid.{m} J']
  {β' : I' ⥤ B} {γ' : J' ⥤ B} {P' : Set I'} {Q' : Set J'}

/-- Replace the first piece for an arbitrary external full subgroupoid. -/
def overLeft (e : Over β β' P P') : Pair β γ P Q ≌ Pair β' γ P' Q :=
  CategoryTheory.Equivalence.mk
    (StrictPair.map e.F e.hF e.pF γ Q) (StrictPair.map e.G e.hG e.pG γ Q)
    (unit e.F e.G e.hF e.hG e.pF e.pG e.η e.hη γ Q)
    (counit e.F e.G e.hF e.hG e.pF e.pG e.ε e.hε γ Q)

/-- Change the internal piece and transport the fixed exterior to
its presentation in the other cover, over the same shared reading. -/
def overBoth (e : Over β β' P P') (f : Over γ γ' Q Q') :
    Pair β γ P Q ≌ Pair β' γ' P' Q' :=
  (overLeft β γ P Q e).trans ((interchange β' γ P' Q).trans
    ((overLeft γ β' Q P' f).trans (interchange γ' β' Q' P')))

end SHIGURE.Ariadne.Replacement
