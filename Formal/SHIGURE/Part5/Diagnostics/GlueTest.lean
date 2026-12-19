import Formal.SHIGURE.Part5.Diagnostics.GlueArea
import Formal.SHIGURE.Part5.Diagnostics.CellExample

/-!
# 定理16.24　実際の交差に残るループ

## Implementation notes

同じ一頂点の系を二点の異なる領域で選ぶ。三つの位置が同じ辺を使う面も含めて、セル集合の交差と支持領域の交差を比較する。
-/

open CategoryTheory
universe u v w i r
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {K M N : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}

open Example

/-- 定理16.24 の二つの点の両方で見えるループ。 -/
def pair : Area loop Bool Unit where
  support := Support.generated loop (fun _ => Set.univ)
  mono := Support.generated_mono _
  values _ := Set.univ

/-- 定理16.24 の検査用の三重出現を持つ面。異なる二点を同じ面の可視性に使う。 -/
def common : ((pair.meet {false} {true}).cells ()).F :=
  ⟨(),(false,true),⟨⟨by simp [pair,Support.generated_f_vertices],rfl⟩,
    by simp [pair,Support.generated_f_vertices],rfl⟩,Set.mem_univ _,Set.mem_univ _⟩

/-- 定理16.24 の二つの条件が別々の点で成立し、同じ点での成立は不可能な例。 -/
theorem separate_points :
    Area.Seen Set.univ {false} Set.univ ∧ Area.Seen Set.univ {true} Set.univ ∧
    ¬ Area.Seen Set.univ ({false} ∩ {true}) Set.univ := by
  refine ⟨⟨false,⟨Set.mem_univ _,rfl⟩,Set.mem_univ _⟩,
    ⟨true,⟨Set.mem_univ _,rfl⟩,Set.mem_univ _⟩,?_⟩
  rintro ⟨x,⟨_,hx,hy⟩,_⟩
  exact Bool.false_ne_true ((show x = false from hx).symm.trans hy)

/-- 定理16.24 の支持領域の交差で選ぶと全ての面を失う。 -/
theorem no_common_point :
    IsEmpty ((pair.part ({false} ∩ {true})).cells ()).F := by
  constructor
  rintro ⟨g,t,⟨_,ht⟩,_⟩
  exact separate_points.2.2 ⟨t,⟨Set.mem_univ _,ht⟩,Set.mem_univ _⟩

/-- 定理16.24 の実セル交差は定義16.1 の面関数の交代和を計算できる。 -/
theorem common_d1 (z : Family.C1 (pair.meet {false} {true}).cells ℚ) :
    ((pair.meet {false} {true}).complex ℚ).d 1 2 z () common =
      z () (((pair.meet {false} {true}).cells ()).e01 common) := by
  rw [Family.complex_d_one]
  change (((pair.meet {false} {true}).cells ()).d1 ℚ (z ())) common = _
  rw [Cells.d1_apply]
  let a := z () (((pair.meet {false} {true}).cells ()).e01 common)
  change a - a + a = a
  rw [sub_self,zero_add]

end SHIGURE.Diagnostic.Gluing
