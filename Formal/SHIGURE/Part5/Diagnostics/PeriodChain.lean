import Formal.SHIGURE.Part5.Diagnostics.CellHomology

/-!
# 定理16.15　双対チェインのホモロジーの代表元

## Implementation notes

定義16.1 の classOf と同じ商の計算を下向きの複体に適用する。
双対チェインの微分の像は一つ上の次数から来る。代表元の操作には可換環で十分である。
-/

open CategoryTheory HomologicalComplex

universe u v
noncomputable section
namespace SHIGURE.Diagnostic

variable {Λ : Type v} [CommRing Λ] (D : ChainComplex (ModuleCat.{u} Λ) ℤ) (n : ℤ)

/-- 定理16.15 の閉元の API。整数次数の一つ下の項への微分の核を使う。 -/
def chainCyclesIso : D.cycles n ≅ ModuleCat.of Λ (LinearMap.ker (D.d n (n-1)).hom) :=
  D.cyclesIsoSc' (n+1) n (n-1)
    ((ComplexShape.down ℤ).prev_eq' rfl)
    ((ComplexShape.down ℤ).next_eq' (sub_add_cancel n 1)) ≪≫
    (D.sc' (n+1) n (n-1)).moduleCatCyclesIso

/-- 定理16.15 の `chainCyclesIso` の API。核の元から取り出したチェインは元の値に等しい。 -/
theorem chainCyclesIso_inv_iCycles :
    (chainCyclesIso D n).inv ≫ D.iCycles n =
      ModuleCat.ofHom (LinearMap.ker (D.d n (n-1)).hom).subtype := by
  simp only [chainCyclesIso, Iso.trans_inv, Category.assoc, cyclesIsoSc'_inv_iCycles,
    ShortComplex.moduleCatCyclesIso_inv_iCycles]
  rfl

/-- 定理16.15 のホモロジーの商表示。三項の複体条件は `D.d_comp_d` が与える。 -/
def chainHomologyIso : D.homology n ≅ ModuleCat.of Λ
    ((LinearMap.ker (D.d n (n-1)).hom) ⧸
      LinearMap.range (D.sc' (n+1) n (n-1)).moduleCatToCycles) :=
  D.homologyIsoSc' (n+1) n (n-1)
    ((ComplexShape.down ℤ).prev_eq' rfl)
    ((ComplexShape.down ℤ).next_eq' (sub_add_cancel n 1)) ≪≫
    (D.sc' (n+1) n (n-1)).moduleCatHomologyIso

/-- 定理16.15 の閉元の類。核の元を複体の標準射でホモロジーへ送る。 -/
def chainClass : LinearMap.ker (D.d n (n-1)).hom →ₗ[Λ] D.homology n :=
  ((chainCyclesIso D n).inv ≫ D.homologyπ n).hom

/-- 定理16.15 の `chainClass` の API。商表示では閉元をその剰余類に送る。 -/
theorem chainHomologyIso_chainClass (z : LinearMap.ker (D.d n (n-1)).hom) :
    (chainHomologyIso D n).hom (chainClass D n z) = Submodule.Quotient.mk z := by
  change ((chainCyclesIso D n).inv ≫ D.homologyπ n ≫ (chainHomologyIso D n).hom) z = _
  simp only [chainCyclesIso, chainHomologyIso, Iso.trans_inv, Iso.trans_hom, Category.assoc,
    π_homologyIsoSc'_hom_assoc, ShortComplex.π_moduleCatCyclesIso_hom, Iso.inv_hom_id_assoc]
  rfl

/-- 定理16.15 の `chainClass` の全射性。各類が閉元の代表を持つことは標準射の全射性から従う。 -/
theorem chainClass_surjective : Function.Surjective (chainClass D n) :=
  (ModuleCat.epi_iff_surjective ((chainCyclesIso D n).inv ≫ D.homologyπ n)).mp inferInstance

/-- 定理16.15 の `chainClass` の零性判定。一つ上の次数からの微分による像への所属を元の加群で判定する。 -/
theorem chainClass_eq_zero_iff (z : LinearMap.ker (D.d n (n-1)).hom) :
    chainClass D n z = 0 ↔ z.val ∈ LinearMap.range (D.d (n+1) n).hom := by
  rw [← (chainHomologyIso D n).toLinearEquiv.map_eq_zero_iff, Iso.toLinearEquiv_apply,
    chainHomologyIso_chainClass, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩

variable {D} {E : ChainComplex (ModuleCat.{u} Λ) ℤ} (F : D ⟶ E)

/-- 定理16.15 の比較を閉元に制限する API。比較の成分を核の同型で取り出す。 -/
def mapCycle (n : ℤ) : LinearMap.ker (D.d n (n-1)).hom →ₗ[Λ]
    LinearMap.ker (E.d n (n-1)).hom :=
  ((chainCyclesIso D n).inv ≫ cyclesMap F n ≫ (chainCyclesIso E n).hom).hom

/-- 定理16.15 の `mapCycle` の API。閉元の像の値は比較の対応次数の成分で計算できる。 -/
theorem mapCycle_val (n : ℤ) (z : LinearMap.ker (D.d n (n-1)).hom) :
    (mapCycle F n z).val = F.f n z.val := by
  change ((chainCyclesIso D n).inv ≫ cyclesMap F n ≫ (chainCyclesIso E n).hom ≫
    ModuleCat.ofHom (LinearMap.ker (E.d n (n-1)).hom).subtype) z = _
  rw [← chainCyclesIso_inv_iCycles, Iso.hom_inv_id_assoc, cyclesMap_i,
    ← Category.assoc, chainCyclesIso_inv_iCycles]
  rfl

/-- 定理16.15 の自然性。チェイン写像の誘導射は代表元の像の類を与える。 -/
theorem homologyMap_chainClass (n : ℤ) (z : LinearMap.ker (D.d n (n-1)).hom) :
    homologyMap F n (chainClass D n z) = chainClass E n (mapCycle F n z) := by
  change ((chainCyclesIso D n).inv ≫ D.homologyπ n ≫ homologyMap F n) z =
    ((chainCyclesIso D n).inv ≫ cyclesMap F n ≫ (chainCyclesIso E n).hom ≫
      (chainCyclesIso E n).inv ≫ E.homologyπ n) z
  rw [homologyπ_naturality, Iso.hom_inv_id_assoc]

end SHIGURE.Diagnostic
