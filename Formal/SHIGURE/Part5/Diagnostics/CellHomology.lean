import Formal.SHIGURE.Part5.Diagnostics.Three

/-!
# 定義16.1　コホモロジーと閉元の代表

## Implementation notes

定義16.1 の診断係数環と整数次数の複体について、隣接する三項を
`HomologicalComplex.sc'` で取り出し、mathlib の `ShortComplex.moduleCatHomologyIso`
で核の商を得る。商の分母には直前の微分の終域を核へ制限した写像の像を取る。
これにより閉元の代表から定理16.3 で使う `HomologicalComplex.homologyMap` まで
同じコホモロジー対象を使える。別の商複体や代表元の選択は不要である。
有限性は代表元の計算に使わず、診断複体にもその比較にも適用できる形とする。
-/

open CategoryTheory HomologicalComplex

universe u v
noncomputable section
namespace SHIGURE.Diagnostic

variable {Λ : Type v} [CommRing Λ] (D : CochainComplex (ModuleCat.{u} Λ) ℤ) (n : ℤ)

/-- 定義16.1 の閉元の API。整数次数の次の項への微分の核を使う。 -/
def cocyclesIso : D.cycles n ≅ ModuleCat.of Λ (LinearMap.ker (D.d n (n+1)).hom) :=
  D.cyclesIsoSc' (n-1) n (n+1)
    ((ComplexShape.up ℤ).prev_eq' (sub_add_cancel n 1))
    ((ComplexShape.up ℤ).next_eq' rfl) ≪≫
    (D.sc' (n-1) n (n+1)).moduleCatCyclesIso

/-- 定義16.1 の `cocyclesIso` の API。核の元から取り出したコチェインは元の値に等しい。 -/
theorem cocyclesIso_inv_iCycles :
    (cocyclesIso D n).inv ≫ D.iCycles n =
      ModuleCat.ofHom (LinearMap.ker (D.d n (n+1)).hom).subtype := by
  simp only [cocyclesIso, Iso.trans_inv, Category.assoc, cyclesIsoSc'_inv_iCycles,
    ShortComplex.moduleCatCyclesIso_inv_iCycles]
  rfl

/-- 定義16.1 のコホモロジーの商表示。三項の複体条件は `D.d_comp_d` が与える。 -/
def cohomologyIso : D.homology n ≅ ModuleCat.of Λ
    ((LinearMap.ker (D.d n (n+1)).hom) ⧸
      LinearMap.range (D.sc' (n-1) n (n+1)).moduleCatToCycles) :=
  D.homologyIsoSc' (n-1) n (n+1)
    ((ComplexShape.up ℤ).prev_eq' (sub_add_cancel n 1))
    ((ComplexShape.up ℤ).next_eq' rfl) ≪≫
    (D.sc' (n-1) n (n+1)).moduleCatHomologyIso

/-- 定義16.1 の閉元の類。核の元を複体の標準射でコホモロジーへ送る。 -/
def classOf : LinearMap.ker (D.d n (n+1)).hom →ₗ[Λ] D.homology n :=
  ((cocyclesIso D n).inv ≫ D.homologyπ n).hom

/-- 定義16.1 の `classOf` の API。商表示では閉元をその剰余類に送る。 -/
theorem cohomologyIso_classOf (z : LinearMap.ker (D.d n (n+1)).hom) :
    (cohomologyIso D n).hom (classOf D n z) = Submodule.Quotient.mk z := by
  change ((cocyclesIso D n).inv ≫ D.homologyπ n ≫ (cohomologyIso D n).hom) z = _
  simp only [cocyclesIso, cohomologyIso, Iso.trans_inv, Iso.trans_hom, Category.assoc,
    π_homologyIsoSc'_hom_assoc, ShortComplex.π_moduleCatCyclesIso_hom, Iso.inv_hom_id_assoc]
  rfl

/-- 定義16.1 の `classOf` の全射性。各類が閉元の代表を持つことは標準射の全射性から従う。 -/
theorem classOf_surjective : Function.Surjective (classOf D n) :=
  (ModuleCat.epi_iff_surjective ((cocyclesIso D n).inv ≫ D.homologyπ n)).mp inferInstance

/-- 定義16.1 の `classOf` の零性判定。直前の微分による像への所属を元の加群で判定する。 -/
theorem classOf_eq_zero_iff (z : LinearMap.ker (D.d n (n+1)).hom) :
    classOf D n z = 0 ↔ z.val ∈ LinearMap.range (D.d (n-1) n).hom := by
  rw [← (cohomologyIso D n).toLinearEquiv.map_eq_zero_iff, Iso.toLinearEquiv_apply,
    cohomologyIso_classOf, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩

variable {D} {E : CochainComplex (ModuleCat.{u} Λ) ℤ} (F : D ⟶ E)

/-- 命題16.2 の比較を閉元に制限する API。比較の成分を核の同型で取り出す。 -/
def mapCocycle (n : ℤ) : LinearMap.ker (D.d n (n+1)).hom →ₗ[Λ]
    LinearMap.ker (E.d n (n+1)).hom :=
  ((cocyclesIso D n).inv ≫ cyclesMap F n ≫ (cocyclesIso E n).hom).hom

/-- 命題16.2 の `mapCocycle` の API。閉元の像の値は比較の対応次数の成分で計算できる。 -/
theorem mapCocycle_val (n : ℤ) (z : LinearMap.ker (D.d n (n+1)).hom) :
    (mapCocycle F n z).val = F.f n z.val := by
  change ((cocyclesIso D n).inv ≫ cyclesMap F n ≫ (cocyclesIso E n).hom ≫
    ModuleCat.ofHom (LinearMap.ker (E.d n (n+1)).hom).subtype) z = _
  rw [← cocyclesIso_inv_iCycles, Iso.hom_inv_id_assoc, cyclesMap_i,
    ← Category.assoc, cocyclesIso_inv_iCycles]
  rfl

/-- 命題16.2 から定理16.3 に渡す自然性。コチェイン写像の誘導射は代表元の像の類を与える。 -/
theorem homologyMap_classOf (n : ℤ) (z : LinearMap.ker (D.d n (n+1)).hom) :
    homologyMap F n (classOf D n z) = classOf E n (mapCocycle F n z) := by
  change ((cocyclesIso D n).inv ≫ D.homologyπ n ≫ homologyMap F n) z =
    ((cocyclesIso D n).inv ≫ cyclesMap F n ≫ (cocyclesIso E n).hom ≫
      (cocyclesIso E n).inv ≫ E.homologyπ n) z
  rw [homologyπ_naturality, Iso.hom_inv_id_assoc]

end SHIGURE.Diagnostic
