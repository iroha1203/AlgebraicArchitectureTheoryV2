import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsDetection

/-! # Identity restriction in the edge tests of Theorem 10.6 -/

noncomputable section
namespace SHIGURE.Transition
open CategoryTheory
universe u v w t a b c d u' v' w' t' a' b' c' d'
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {U : Type a} [Category.{b} U] {T : Type c} [Category.{d} T]
  {p q : C ⥤ D}

/-- Do not change the chart or the overlap. -/
def Change.identity (p q : C ⥤ D) : Change p q p q (𝟭 _) (𝟭 _) :=
  ⟨Iso.refl _, Iso.refl _⟩

/-- Every edge has the prescribed exchange with a unit restriction. -/
def Edge.identity {x y : C ⥤ T} (L : Edge p q x y) :
    Edge.Exchange (Change.identity p q) L L (R := 𝟭 _) (Iso.refl _) (Iso.refl _) where
  iso := Iso.refl _
  src X := by
    change 𝟙 _ ≫ L.comparison.src.hom.app X =
      L.comparison.src.hom.app X ≫ L.restrict.map (𝟙 _) ≫ 𝟙 _
    simp
  tgt X := by
    change 𝟙 _ ≫ L.comparison.tgt.hom.app X =
      L.comparison.tgt.hom.app X ≫ L.restrict.map (𝟙 _) ≫ 𝟙 _
    simp

/-- The identity comparisons agree at the shared vertices. -/
def Tests.identity (L : Tests p q U T) :
    Tests.Exchange (Change.identity p q) L L (𝟭 _) (𝟭 _) :=
  ⟨Iso.refl _, Iso.refl _, Iso.refl _, Iso.refl _,
    L.diag.identity, L.first.identity, L.second.identity, L.outer.identity⟩

end SHIGURE.Transition
