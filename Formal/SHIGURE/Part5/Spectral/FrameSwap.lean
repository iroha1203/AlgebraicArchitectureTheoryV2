import Formal.SHIGURE.Part5.Spectral.FrameComponent

/-!
# 付録D.5 末尾　第6章の自由加群層での成分の反例

## Implementation notes

成分を読む自己射は可逆とは限らない。そこで第2直和因子への射影は
`SheafOfModules.freeHomEquiv` で標準生成元の像から構成し、基底の交換だけを
第6章の `freeSheafAutomorphismMulEquiv` で持ち上げる。こうして同じ加群層上の
式 (6.4) の作用で固定成分と同時輸送した読み出しを比較する。
-/

open Matrix CategoryTheory AlgebraicGeometry Opposite SHIGURE.RealizationFamilies
open SHIGURE.RealizationFamilies.Quotient

noncomputable section
universe u
namespace SHIGURE.Diagnostic.Spectral

variable (B : Scheme.{u})

/-- 付録D.5 末尾の階数 2 の反例の自己射。任意の基底スキームで
第1生成元を零に送り、第2生成元を保つ。 -/
def freeSecondProjection : End (Marked.freeModuleSheaf B 2) :=
  (SheafOfModules.freeHomEquiv (Marked.freeModuleSheaf B 2)).symm
    (fun j : ULift.{u} (Fin 2) => (Marked.freeModuleSheaf B 2).unitHomEquiv
      (if j.down = 0 then 0 else SheafOfModules.ιFree (R := B.ringCatSheaf) j))

/-- 付録D.5 の反例で使う生成元ごとの計算。第6章の自由性だけを使う。 -/
private theorem ιFree_freeSecondProjection (j : ULift.{u} (Fin 2)) :
    SheafOfModules.ιFree (R := B.ringCatSheaf) j ≫ freeSecondProjection B =
      if j.down = 0 then 0 else SheafOfModules.ιFree (R := B.ringCatSheaf) j := by
  rw [← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply (M := Marked.freeModuleSheaf B 2)
      (freeSecondProjection B) j, freeSecondProjection,
    Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- 付録D.5 末尾の対角行列を第6章の指定基底で得る。基底スキームの
標準切断の座標は `freeModuleSheafSectionsEquiv_ιFree` が与える。 -/
theorem mat_freeSecondProjection :
    mat B 2 (freeSecondProjection B) = diagonal ![(0 : Γ(B, ⊤)), 1] := by
  ext i j
  let e := SchemeDescent.freeModuleSheafSectionsEquiv B ⊤ 2
  have hgen : e.symm (Pi.single j 1) =
      (SheafOfModules.ιFree (R := B.ringCatSheaf) (⟨j⟩ : ULift.{u} (Fin 2))).val.app
        (op ⊤) (1 : Γ(B, ⊤)) := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (SchemeDescent.freeModuleSheafSectionsEquiv_ιFree B ⊤ 2 j 1).symm
  rw [mat_apply, hgen]
  change e ((SheafOfModules.ιFree (R := B.ringCatSheaf) (⟨j⟩ : ULift.{u} (Fin 2)) ≫
    freeSecondProjection B).val.app (op ⊤) (1 : Γ(B, ⊤))) i = _
  rw [ιFree_freeSecondProjection]
  fin_cases j
  · rw [if_pos (by decide)]
    change e 0 i = _
    rw [map_zero]
    fin_cases i <;> simp
  · rw [if_neg (by decide)]
    trans (Pi.single 1 1 : Fin 2 → Γ(B, ⊤)) i
    · exact congrFun (SchemeDescent.freeModuleSheafSectionsEquiv_ιFree B ⊤ 2 1 1) i
    fin_cases i <;> simp

/-- 付録D.5 末尾の基底交換を式 (6.4) の自由加群層上で実行する。
任意の基底スキームで固定成分は順に 0 と 1、同時輸送した値は 0 となる。 -/
theorem first_entry_free_swap :
    let A := freeSecondProjection B
    let g := GeneralLinearGroup.swap Γ(B, ⊤) (0 : Fin 2) 1
    let f := (freeSheafAutomorphismMulEquiv B 2).symm g
    mat B 2 A 0 0 = 0 ∧ mat B 2 (f.hom ≫ A ≫ f.inv) 0 0 = 1 ∧
      ((LinearMap.proj (R := Γ(B, ⊤)) (φ := fun _ : Fin 2 => Γ(B, ⊤)) 0).comp g.val.mulVecLin)
        (mat B 2 (f.hom ≫ A ≫ f.inv) *ᵥ (g⁻¹.val *ᵥ Pi.single 0 1)) = 0 := by
  dsimp only
  rw [mat_conj, MulEquiv.apply_symm_apply, mat_freeSecondProjection]
  exact first_entry_swap Γ(B, ⊤)

/-- 付録D.5 末尾の非不変性。第6章の自由加群層のフレーム変更でも
固定成分は変わり得る。大域切断環の非自明性は 0 と 1 の区別にのみ用いる。 -/
theorem not_first_entry_free_invariant [Nontrivial Γ(B, ⊤)] :
    ¬ ∀ (f : Aut (Marked.freeModuleSheaf B 2)) (A : End (Marked.freeModuleSheaf B 2)),
      mat B 2 (f.hom ≫ A ≫ f.inv) 0 0 = mat B 2 A 0 0 := by
  intro h
  obtain ⟨h₀, h₁, _⟩ := first_entry_free_swap B
  exact one_ne_zero (h₁.symm.trans ((h _ _).trans h₀))

end SHIGURE.Diagnostic.Spectral
