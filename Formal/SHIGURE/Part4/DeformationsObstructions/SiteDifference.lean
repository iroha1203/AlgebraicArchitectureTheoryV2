import Formal.SHIGURE.Part4.DeformationsObstructions.SiteEntries
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteLow

/-! # The actual ordered differences of Section 12.7 -/

noncomputable section
namespace SHIGURE.SiteCech
open CategoryTheory CategoryTheory.Limits
universe u v w t
variable {C : Type u} [Category.{v} C] {W : C} {I : Type w} (U : I → Over W)
  {n m l : ℕ}
open Opposite Nerve
variable {U} (N : Nerve U) (M : Cᵒᵖ ⥤ Ab.{t})

/-- Restrict from the given cover member through the shortened tuple. -/
theorem component_encode (x : Entries (U := U) M) (s : Fin 2 → I) (i : Fin 2) :
    component N M s i (encode N M x) =
      M.map (N.proj s (i.succAbove 0)).left.op (x (s (i.succAbove 0))) := by
  change M.map (N.omitAt s i).left.op
    (M.map (N.proj (face s i) 0).left.op (x (s (i.succAbove 0)))) = _
  rw [← ConcreteCategory.comp_apply,← M.map_comp,← op_comp,← Over.comp_left,omitAt_proj]
  rfl

/-- In (12.7) the later section occurs with positive sign. -/
theorem difference (x : Entries (U := U) M) (s : Fin 2 → I) :
    delta N M 0 (encode N M x) s =
      M.map (N.proj s 1).left.op (x (s 1)) -
      M.map (N.proj s 0).left.op (x (s 0)) := by
  rw [delta_zero,component_encode,component_encode]
  rfl

/-- Restriction along two arrows over W preserves their equality on the product. -/
theorem agree (x : Entries (U := U) M) (h : delta N M 0 (encode N M x) = 0)
    {i j : I} {Z : Over W} (a : Z ⟶ U i) (b : Z ⟶ U j) :
    M.map a.left.op (x i) = M.map b.left.op (x j) := by
  have e := congrFun h (pair i j)
  rw [difference,Pi.zero_apply,sub_eq_zero] at e
  have g := congrArg (M.map (N.combine a b).left.op) e.symm
  rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← M.map_comp,← M.map_comp,
    ← op_comp,← op_comp,← Over.comp_left,← Over.comp_left,
    (N.combine_proj a b).1,(N.combine_proj a b).2] at g
  exact g

end SHIGURE.SiteCech
