import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Coordinates
import Formal.SHIGURE.Part5.Diagnostics.MayerMaps

/-!
# 例20.15　二領域から実セル交差への差制限

## Implementation notes

定理16.24 の差制限は二項直和から出る射である。加群の直積との標準同型を
用いて、二つの定数関数が実セル交差へ送る値を計算する。交差上では
各連結成分が同じ値を受け取るため、交差の連結性は要求しない。
-/

namespace SHIGURE.LawSupport

open CategoryTheory CategoryTheory.Limits Diagnostic Diagnostic.Gluing HomologicalComplex
universe u v r
noncomputable section
variable {K : Cells.{u}} {T : Type v} (P : Area K T Unit) (Λ : Type r) [Field Λ]
    (A B : Set T)

/-- 二項直和の座標で、二つの射の差を作用させる。 -/
theorem biprod_difference {M N U : ModuleCat.{u} Λ} (f : M ⟶ U) (g : N ⟶ U)
    (x : M) (y : N) :
    (biprod.desc f (-g)) ((ModuleCat.biprodIsoProd M N).inv (x, y)) = f x - g y := by
  rw [← ModuleCat.comp_apply, biprod.desc_eq, Preadditive.comp_add,
    ← Category.assoc, ← Category.assoc, ModuleCat.biprodIsoProd_inv_comp_fst,
    ModuleCat.biprodIsoProd_inv_comp_snd, sub_eq_add_neg]
  rfl

variable (ha : Function.Bijective (constantVertex (((P.part A).cells ())) Λ))
    (hb : Function.Bijective (constantVertex (((P.part B).cells ())) Λ))

/-- 例20.15 の二領域の零次の直和で使う座標。 -/
def localCoord : (Λ × Λ) ≃ₗ[Λ]
    (((P.part A).complex Λ).homology 0 ⊞ ((P.part B).complex Λ).homology 0 :
      ModuleCat.{max u r} Λ) :=
  ((regionCoord _ Λ ha).prodCongr (regionCoord _ Λ hb)).trans
    (ModuleCat.biprodIsoProd _ _).symm.toLinearEquiv

/-- 例20.15 の定理16.24 の差制限。任意の二座標を定数関数の差の類に送る。 -/
theorem local_difference (x y : Λ) :
    P.toMeet Λ A B 0 (localCoord P Λ A B ha hb (x, y)) =
      constantClass (P.meet A B) Λ (x - y) := by
  rw [Area.toMeet_eq]
  change (biprod.desc (homologyMap (P.fstRes Λ A B) 0) (-homologyMap (P.sndRes Λ A B) 0))
    ((ModuleCat.biprodIsoProd _ _).inv
      (constantClass (P.part A) Λ x, constantClass (P.part B) Λ y)) = _
  rw [biprod_difference, Area.fstRes_eq, Area.sndRes_eq, constantClass_map,
    constantClass_map, map_sub]

end
end SHIGURE.LawSupport
