import Formal.SHIGURE.Part5.Transport.CompleteMeaning
import Formal.SHIGURE.Part5.Transport.SolutionRuleTest

/-!
# 系14.10a　ビットを入れ替える名前対応

## Implementation notes

出力記録の座標とパラメータの座標をともに入れ替え、
規則の適用域を空の条件族で与える。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
  SHIGURE.Transport.Solution.BitRules
noncomputable section
namespace SHIGURE.Transport.Solution.Complete.Bits

/-- ビットの座標変換。 -/
def flip : Bool ≃ Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩

/-- 記録の座標変換。 -/
def swap : Discrete Bool ≃ Discrete Bool where
  toFun x := .mk (flip x.as)
  invFun x := .mk (flip.symm x.as)
  left_inv x := Discrete.ext (flip.symm_apply_apply x.as)
  right_inv x := Discrete.ext (flip.apply_symm_apply x.as)

/-- 全域の零項規則を異なる座標で読む。 -/
def coord : Coordinates data where
  data _ := Discrete Bool
  param _ := Bool
  t _ := swap
  p _ := flip
  test _ := .all (I := Empty) Empty.elim
  describes _ := Set.ext fun _ => ⟨fun _ => Set.mem_univ _,fun _ i => Empty.elim i⟩

/-- 真だけを選ぶ式。 -/
def positive : Test (Discrete Bool) := .equal swap id (fun _ => Discrete.mk true)

/-- 条件も同じ名前対応で書き換える必要がある。 -/
theorem moved :
    Discrete.mk false ∈ (positive.move swap).holds ∧
      Discrete.mk false ∉ positive.holds :=
  ⟨(positive.move_iff swap (Discrete.mk true)).mpr rfl,
    fun h => Bool.false_ne_true (congrArg Discrete.as h)⟩

/-- ビットを変える記録と証人の実際の輸送。 -/
def read := coord.reading (rules id) (fun _ => .either positive (.neg positive))
  (fun _ => Set.ext fun _ => ⟨fun _ => Set.mem_univ _,fun _ => Classical.em _⟩)

/-- 任意の比較を含めて圏同値になる。 -/
theorem raw : read.raw.IsEquivalence := coord.raw_equivalence

end SHIGURE.Transport.Solution.Complete.Bits
