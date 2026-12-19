import Formal.SHIGURE.Part5.Operations.PrimitiveRestore
import Formal.SHIGURE.Part5.Operations.Graph
import Formal.SHIGURE.Part5.Diagnostics.Three
import Formal.SHIGURE.Part5.Diagnostics.CellHomology

/-!
# 構成16.12　実際の不一致の複体

## Implementation notes

状態空間を原点で係数群に同定する。辺までの部分は任意のセル系に定義でき、面が空のグラフではこれで全体になる。
-/

open CategoryTheory
universe u z
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable {S L : Type u} (K : Cells.{z}) (R : L × S → L × S → Prop)

/-- 構成16.12 の実際の操作における頂点補正の微分。 -/
def diff : (K.V → Moves R) →ₗ[ℤ] (K.E → Moves R) where
  toFun n e := n (K.t e) - n (K.s e)
  map_add' _ _ := by ext; simp only [Pi.add_apply]; abel
  map_smul' _ _ := by ext; simp only [RingHom.id_apply,Pi.smul_apply,smul_sub]

/-- 構成16.12 の微分の座標。 -/
theorem diff_apply (n : K.V → Moves R) (e : K.E) :
    diff K R n e = n (K.t e) - n (K.s e) := rfl

/-- 構成16.12 のグラフの三項表示。次数二は辺までの複体なので零。 -/
def actualShort : ShortComplex (ModuleCat.{max z u} ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom (diff K R)) (0 : _ ⟶ ModuleCat.of ℤ (PUnit.{max z u + 1}))
    Limits.comp_zero

/-- 構成16.12 のグラフ上の実際の操作の複体。 -/
def actual : CochainComplex (ModuleCat.{max z u} ℤ) ℤ := Three.complex (actualShort K R)

/-- 構成16.12 の第一微分は頂点補正の差。 -/
theorem actual_d_zero : (actual K R).d 0 1 = ModuleCat.ofHom (diff K R) := Three.d_zero _

/-- 構成16.12 の第二微分は零。 -/
theorem actual_d_one : (actual K R).d 1 2 = 0 := Three.d_one _

/-- 構成16.12 の実際の不一致は任意の辺値について閉じている。 -/
def closed (g : K.E → Moves R) : LinearMap.ker ((actual K R).d 1 2).hom :=
  ⟨g,by rw [LinearMap.mem_ker,actual_d_one]; rfl⟩

/-- 構成16.12 の辺値の類。 -/
def edgeClass (g : K.E → Moves R) := classOf (actual K R) 1 (closed K R g)

/-- 構成16.12 の実際の類が消えることと整数補正の存在の同値。 -/
theorem edgeClass_zero_iff (g : K.E → Moves R) :
    edgeClass K R g = 0 ↔ ∃ n, diff K R n = g := by
  rw [edgeClass,classOf_eq_zero_iff]
  rfl

end SHIGURE.Diagnostic.Operation
