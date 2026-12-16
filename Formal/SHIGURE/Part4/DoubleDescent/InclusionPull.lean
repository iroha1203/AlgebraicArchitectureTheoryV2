import Formal.SHIGURE.Part4.DoubleDescent.InclusionRestriction

/-! # Transport of gluing squares to smaller contexts -/

noncomputable section
namespace SHIGURE.Inclusion
open CategoryTheory Opposite
universe u v w
variable {C : Type u} [Preorder C] (F : Cᵒᵖ ⥤ Cat.{v,w}) {U V W Z T S : C}
  {h : V ≤ U} {k : V ≤ T} {l : V ≤ S}
  {A : Fiber F U} {B : Fiber F T} {D : Fiber F S}
  (f : (res F h).obj A ⟶ (res F k).obj B)

/-- Further restriction of the diagonal identity. -/
theorem pull_id (g : W ≤ V) :
    pull F (𝟙 ((res F h).obj A)) g = 𝟙 _ := by
  simp [pull]

/-- Further restriction preserves the composite in the cocycle condition. -/
theorem pull_comp (b : (res F k).obj B ⟶ (res F l).obj D) (g : W ≤ V) :
    pull F (f ≫ b) g = pull F f g ≫ pull F b g := by
  simp [pull]

/-- Successive restrictions of an overlap arrow agree with direct restriction. -/
theorem pull_pull (g : W ≤ V) (r : Z ≤ W) :
    pull F (pull F f g) r = pull F f (r.trans g) := by
  have a := Functor.congr_hom (res_comp F g r) f
  simp only [Functor.comp_map] at a
  simp only [pull, Functor.map_comp, eqToHom_map, a]
  simp

/-- The identity inclusion returns the original overlap arrow. -/
theorem pull_self : pull F f (le_refl V) = f := by
  have e : res F (le_refl V) = 𝟭 (Fiber F V) :=
    congrArg Cat.Hom.toFunctor (F.map_id (op V))
  rw [pull, Functor.congr_hom e f]
  simp

end SHIGURE.Inclusion
