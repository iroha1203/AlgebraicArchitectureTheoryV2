import Formal.SHIGURE.Part5.Transport.ContextGridWitness
import Formal.SHIGURE.Part5.Transport.ContextColorChange

/-!
# 定理14.10　色の比較と証人の二成分

## Implementation notes

零項規則が生成しない記録 blank を使う。証人の左成分は解族の入力に
渡した許容記録の比較そのもの、右成分は保持したビットの恒等となる。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
noncomputable section
namespace SHIGURE.Transport.Solution.TwoColors

/-- どちらの端点でも、非厳密な二経路の証人比較を記録とビットに射影して計算する。 -/
theorem witness_components (p : EndpointChoice) :
    (grid.witnessIso (i := true) (.left .here) (a := ⟨false⟩) (b := ⟨true⟩) () blank).hom =
      (((action p).r.naturality (a := ⟨false⟩) (b := ⟨true⟩) ()).hom.app
        (show AdmissibleGroupoid data rule.Q from ⟨blank,Set.mem_univ blank⟩)).hom ∧
    (grid.witnessIso (i := false) (.right .here) (a := ⟨false⟩) (b := ⟨true⟩) () blank).hom =
      𝟙 (Discrete.mk false) := by
  rw [retained p]
  exact ⟨(Category.id_comp ((colors true false blank).hom ≫ 𝟙 _)).trans (Category.comp_id _),
    (Category.id_comp (𝟙 (Discrete.mk false) ≫ 𝟙 _)).trans (Category.comp_id _)⟩

end SHIGURE.Transport.Solution.TwoColors
