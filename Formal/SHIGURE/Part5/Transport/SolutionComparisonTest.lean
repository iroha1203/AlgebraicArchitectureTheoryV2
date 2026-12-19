import Formal.SHIGURE.Part5.Transport.SolutionRuleTest
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# 設定14.9(1)　比較不変性と比較の輸送

## Implementation notes

二つの値のどちらからも他方へ比較できる記録と、離散的な記録を
同じ零項規則で生成する。許容部分集合と比較の写像について、
規則との可換性だけでは導けない性質を調べる。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
noncomputable section
namespace SHIGURE.Transport.Solution.BitRules

/-- どの二記録も同型になる零項規則。 -/
def joined : RuleData shape where
  Data _ := Core (Codiscrete Bool)
  Parameter _ := Bool
  domain _ := Set.univ
  interpret _ x := ⟨⟨x.val.1⟩⟩

/-- 全比較は余離散圏の同型で与える。 -/
instance joinedGroupoid : Groupoid (joined.Data shape.outputType) :=
  inferInstanceAs (Groupoid (Core (Codiscrete Bool)))

/-- 指定ビットの記録。 -/
def atBit (b : Bool) : joined.Data shape.outputType :=
  (⟨⟨b⟩⟩ : Core (Codiscrete Bool))

/-- 偽から真への比較。 -/
def jump : atBit false ⟶ atBit true :=
  ⟨⟨(),(),rfl,rfl⟩⟩

/-- 全体は比較不変だが、同じ規則で真だけを許すと不変性に反する。 -/
theorem invariant_test :
    ComparisonInvariant joined (fun _ => Set.univ) ∧
    ¬ ComparisonInvariant joined
      (fun _ x => (show Core (Codiscrete Bool) from x).of.as = true) :=
  ⟨fun _ => Iff.rfl,fun h => Bool.false_ne_true ((h jump).mpr rfl)⟩

/-- 余離散から離散へビットの写像を適用し、パラメータにも同じ写像を施す。 -/
def toDiscrete (f : Bool → Bool) : RuleMap joined data where
  onData _ x := Discrete.mk (f (show Core (Codiscrete Bool) from x).of.as)
  onParameter _ := f
  domain_mem _ _ := Set.mem_univ _
  interpret_comm _ _ := rfl

/-- 定数への輸送には比較の作用がある。 -/
def joinedCollapse : Comparisons (toDiscrete (fun _ => false)) where
  send _ := 𝟙 _
  identity _ := rfl
  composition _ _ := (Category.id_comp _).symm

/-- 同じ記録を同じビットへ送ると、規則を保っても比較を運べない。 -/
theorem no_comparisons : ¬ Nonempty (Comparisons (toDiscrete id)) :=
  fun ⟨c⟩ => Bool.false_ne_true (Discrete.eq_of_hom (c.send jump))

end SHIGURE.Transport.Solution.BitRules
