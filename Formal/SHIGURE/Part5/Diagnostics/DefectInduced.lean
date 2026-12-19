import Formal.SHIGURE.Part5.Diagnostics.DefectDimension
import Formal.SHIGURE.Part5.Diagnostics.DefectNatural
import Formal.SHIGURE.Part5.Diagnostics.DefectFinite

/-!
# 定理16.3　一次コホモロジー上の有理比較

## Implementation notes

有限次元性は有理一次コホモロジーにのみ課し、生成した診断複体では有限なラベルとセルからこれを得る。
-/

open CategoryTheory HomologicalComplex
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Defect
variable {A B C D : CochainComplex (ModuleCat.{u} ℚ) ℤ}

/-- 定理16.3 の比較の一次コホモロジーへの作用。 -/
abbrev oneMap (F : A ⟶ B) := (homologyMap F 1).hom

/-- 定理16.3 の直接比較と二つの比較の同定に使う合成公式。 -/
theorem oneMap_comp (F : A ⟶ B) (G : B ⟶ C) :
    oneMap (F ≫ G) = (oneMap G).comp (oneMap F) := by
  rw [oneMap, homologyMap_comp]
  rfl

/-- 定理16.3 の自然性の入力。命題16.2 の可換式を一次の線形写像へ移す。 -/
theorem oneMap_square {F : A ⟶ B} {G : C ⟶ D} {a : A ⟶ C} {b : B ⟶ D}
    (h : F ≫ b = a ≫ G) :
    (oneMap b).comp (oneMap F) = (oneMap G).comp (oneMap a) := by
  rw [← oneMap_comp, ← oneMap_comp, h]

/-- 定理16.3 の六項完全列と次元対の合成則。前段から後段の順で射を取る。 -/
theorem induced_six [FiniteDimensional ℚ (A.homology 1)] [FiniteDimensional ℚ (B.homology 1)]
    [FiniteDimensional ℚ (C.homology 1)] (F : A ⟶ B) (G : B ⟶ C) :
    let f := oneMap F
    let g := oneMap G
    Function.Injective (includeKer f g) ∧
    (includeKer f g).range = (restrictKer f g).ker ∧
    (restrictKer f g).range = (cancel f g).ker ∧
    (cancel f g).range = (push f g).ker ∧
    (push f g).range = (project f g).ker ∧
    Function.Surjective (project f g) ∧
    (defect (g.comp f)).1 + rank f g = (defect f).1 + (defect g).1 ∧
    (defect (g.comp f)).2 + rank f g = (defect f).2 + (defect g).2 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := six_term_exact (oneMap F) (oneMap G)
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,defect_comp_add_rank _ _⟩

end SHIGURE.Diagnostic.Defect
