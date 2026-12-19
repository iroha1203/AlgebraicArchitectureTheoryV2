import Formal.SHIGURE.Part5.Diagnostics.OrderedRecord

/-!
# 構成16.2a　原始観測から二段階の比較を作る例

## Implementation notes

第1章の二値の構造で一方を空文脈にした被覆を取り、全体を一つの被覆元とする被覆に写す。原始観測は粗側で忘れ、式の値と所属を保つ。
-/

open CategoryTheory SHIGURE.Transport SHIGURE.Transport.Exact SHIGURE.DeclarationContext
universe u w x y z
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

namespace Concrete

/-- 構成16.2a の二値の構造の細かい被覆。 -/
def fine : DeclarationCover (full presentation) where
  Index := Bool
  piece b := if b then empty presentation else full presentation
  subset _ := Set.subset_univ _
  covers h := ⟨false, h⟩

/-- 構成16.2a の二値の構造の粗い被覆。 -/
abbrev coarse := DeclarationCover.identity (full presentation)

/-- 構成16.2a の実例で二つの頂点の所属情報は区別される。 -/
theorem distinguishes (b : Bool) : bits fine refs b false ∧ ¬ bits fine refs b true := by
  rw [bits_iff, bits_iff, closure_le_iff, closure_le_iff]
  refine ⟨Set.subset_univ _, fun h => ?_⟩
  exact Set.notMem_empty _ (h (show Declaration.ofFact (P := presentation) (entry b) ∈ refs b from
    Or.inl (Set.mem_insert _ _)))

/-- 構成16.2a の実例のコチェイン写像。原始観測と文脈への参照は同じ記録から得る。 -/
def comparison (Λ : Type*) [CommRing Λ] :=
  letI : LinearOrder fine.Index := inferInstanceAs (LinearOrder Bool)
  letI : Finite fine.Index := inferInstanceAs (Finite Bool)
  letI : LinearOrder coarse.Index := inferInstanceAs (LinearOrder PUnit)
  letI : Finite coarse.Index := inferInstanceAs (Finite PUnit.{1})
  comparePair data rawValue (fun _ => ()) coarse fine refs (fun _ => PUnit.unit)
    monotone_const (fun _ => Set.subset_univ _) Λ

/-- 構成16.2a の実例で、指定入力の交換と宣言支持の移動を同時に行う。 -/
theorem renamed :
    let t := Native.canonical record (Rename.iso origin Rename.Pair.swap)
    let n := voc t.lift
    let movedRefs := fun i => Exact.declarations n '' refs (Rename.Pair.swap.symm i)
    (fun b => bits (moveCover n fine) movedRefs (Rename.Pair.swap b)) = bits fine refs := by
  intro t n movedRefs
  apply move_bits Rename.Pair.swap n
  intro b
  simp only [movedRefs, Equiv.symm_apply_apply]

end Concrete

end SHIGURE.Diagnostic.Refinement
