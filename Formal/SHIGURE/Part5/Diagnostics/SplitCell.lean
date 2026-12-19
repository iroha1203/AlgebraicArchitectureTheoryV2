import Formal.SHIGURE.Part5.Diagnostics.SplitLabel

/-!
# 定理16.25　単一の Law 値成分と可視セル系の一次コホモロジー

## Implementation notes

定義16.1 の単一ラベル族の複体では添字の宇宙が加群の宇宙に現れる。
可視セル系そのものの複体と同じ圏で複体の同型を取ると宇宙に制約が生じるため、
唯一の座標で評価した閉元と微分の像を比較する。二つの全射の核が一致するので
商の普遍性から一次コホモロジーの線形同型が得られる。ラベル族の有限性は使わない。
-/

universe u v i r
noncomputable section
namespace SHIGURE.Diagnostic.Gluing.Area

variable {K : Cells.{u}} {T : Type v} {I : Type i}
  (P : Area K T I) (k : Type r) [Field k] (l : I)

/-- 定理16.25 の成分計算の補題。定義16.1 の第二微分は唯一の座標で判定できる。 -/
private theorem single_closed_iff (z : Family.C1 (P.single l).cells k) :
    z ∈ LinearMap.ker (((P.single l).complex k).d 1 (1 + 1)).hom ↔
    z ⟨l,rfl⟩ ∈ LinearMap.ker (((P.cells l).cochains k).d 1 (1 + 1)).hom := by
  change ((Family.complex (P.single l).cells k).d 1 2).hom z = 0 ↔
    (((P.cells l).cochains k).d 1 2).hom (z ⟨l,rfl⟩) = 0
  rw [Family.complex_d_one, Cells.cochains_d_one]
  exact (Equiv.piUnique (fun j => ((P.single l).cells j).F → k)).injective.eq_iff.symm

/-- 定理16.25 の成分計算の補題。定義16.1 の頂点関数は唯一の座標の値から復元できる。 -/
private theorem single_exact_iff (z : Family.C1 (P.single l).cells k) :
    z ∈ LinearMap.range (((P.single l).complex k).d (1 - 1) 1).hom ↔
    z ⟨l,rfl⟩ ∈ LinearMap.range (((P.cells l).cochains k).d (1 - 1) 1).hom := by
  change z ∈ LinearMap.range ((Family.complex (P.single l).cells k).d 0 1).hom ↔
    z ⟨l,rfl⟩ ∈ LinearMap.range (((P.cells l).cochains k).d 0 1).hom
  rw [Family.complex_d_zero, Cells.cochains_d_zero]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x ⟨l,rfl⟩, rfl⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := (Equiv.piUnique (fun j => ((P.single l).cells j).V → k)).surjective y
    refine ⟨x, (Equiv.piUnique (fun j => ((P.single l).cells j).E → k)).injective ?_⟩
    exact (congrArg ((P.cells l).d0 k) hx).trans hy

/-- 定理16.25 の成分用 API。§16.9 の体と領域で定義16.1 の一次閉元を評価する。 -/
def singleCocycle :
    LinearMap.ker (((P.single l).complex k).d 1 (1 + 1)).hom →ₗ[k]
      LinearMap.ker (((P.cells l).cochains k).d 1 (1 + 1)).hom where
  toFun z := ⟨z.val ⟨l,rfl⟩, (P.single_closed_iff k l z.val).mp z.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 定理16.25 の成分用 API。定義16.1 の辺関数の値を唯一のラベルで読む。 -/
theorem singleCocycle_val (z : LinearMap.ker (((P.single l).complex k).d 1 (1 + 1)).hom) :
    (P.singleCocycle k l z).val = z.val ⟨l,rfl⟩ := rfl

/-- 定理16.25 の成分用補題。定義16.1 の可視辺上の任意の閉元が単一ラベル族に戻る。 -/
private theorem singleCocycle_surjective : Function.Surjective (P.singleCocycle k l) := by
  rintro ⟨y, hy⟩
  obtain ⟨z, rfl⟩ := (Equiv.piUnique (fun j => ((P.single l).cells j).E → k)).surjective y
  exact ⟨⟨z, (P.single_closed_iff k l z).mpr hy⟩, rfl⟩

/-- 定理16.25 の成分用補題。定義16.1 の類が消える条件は単一座標での評価で保存・反映される。 -/
private theorem single_class_ker :
    LinearMap.ker (classOf ((P.single l).complex k) 1) =
      LinearMap.ker ((classOf ((P.cells l).cochains k) 1).comp (P.singleCocycle k l)) := by
  ext z
  rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.comp_apply,
    classOf_eq_zero_iff, classOf_eq_zero_iff]
  exact P.single_exact_iff k l z.val

/-- 定理16.25 の成分用同型。§16.9 の体上で単一ラベル族から命題16.2 の比較対象へ移る。 -/
def singleEquiv :
    ((P.single l).complex k).homology 1 ≃ₗ[k] ((P.cells l).cochains k).homology 1 :=
  ((classOf _ 1).quotKerEquivOfSurjective (classOf_surjective _ _)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (P.single_class_ker k l) ≪≫ₗ
    ((classOf _ 1).comp (P.singleCocycle k l)).quotKerEquivOfSurjective
      ((classOf_surjective _ _).comp (P.singleCocycle_surjective k l))

/-- 定理16.25 の成分用 API。定義16.1 の閉元の類を唯一の座標の類へ送る。 -/
theorem singleEquiv_classOf (z : LinearMap.ker (((P.single l).complex k).d 1 (1 + 1)).hom) :
    P.singleEquiv k l (classOf _ 1 z) = classOf _ 1 (P.singleCocycle k l z) := by
  simp only [singleEquiv, LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk, LinearMap.comp_apply]

end SHIGURE.Diagnostic.Gluing.Area
