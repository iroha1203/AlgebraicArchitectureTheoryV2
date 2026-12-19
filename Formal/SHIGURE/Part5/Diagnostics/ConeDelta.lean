import Formal.SHIGURE.Part5.Diagnostics.ConeSequence

/-!
# 第16章 §16.2　写像錐の短完全列の連結射

## Implementation notes

本文の射影は `(y,x) ↦ x` なので、回転三角形での負号を避け、`short F` の連結射を
閉元 `x` の持ち上げ `(0,x)` で計算する。次数の同定は Mathlib の自然同型を使う。
普遍閉元 `iCycles` で計算すれば代表元の選択が不要で、任意のアーベル圏で成り立つ。
診断複体の係数加群の圏ではこの仮定は `ModuleCat` のインスタンスが満たす。
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Preadditive
  HomologicalComplex CochainComplex

noncomputable section

namespace SHIGURE.Diagnostic.Cone

variable {C : Type*} [Category* C] [Abelian C]
  {D E : CochainComplex C ℤ} (F : D ⟶ E)

/-- 第16章 §16.2 のシフトのコホモロジーを元の次数に移す同型。
隣接次数の等式は本文の `D[1]^i = D^(i+1)` に由来する。 -/
def shiftH (D : CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j) :
    (D⟦(1 : ℤ)⟧).homology i ≅ D.homology j :=
  (CochainComplex.ShiftSequence.shiftIso C 1 i j ((add_comm 1 i).trans h)).app D

/-- 第16章 §16.2 の `shiftH` に使う普遍閉元のシフト。本文の微分の式で閉性を保つ。 -/
private theorem shift_cycles (D : CochainComplex C ℤ) (i : ℤ) :
    D.iCycles (i + 1) ≫ (D⟦(1 : ℤ)⟧).d i (i + 1) = 0 := by
  change D.iCycles (i + 1) ≫ ((1 : ℤ).negOnePow • D.d (i + 1) (i + 1 + 1)) = 0
  rw [Linear.comp_units_smul, iCycles_d, smul_zero]

/-- 第16章 §16.2 の `shiftH` の逆射を普遍閉元で計算する補題。
シフト後の閉性は `iCycles_d` とシフトの微分から従う。 -/
theorem homologyπ_shiftH_inv (D : CochainComplex C ℤ) (i : ℤ) :
    D.homologyπ (i + 1) ≫ (shiftH D i (i + 1) rfl).inv =
      (D⟦(1 : ℤ)⟧).liftCycles (i := i) (D.iCycles (i + 1)) (i + 1) (by simp)
        (shift_cycles D i) ≫
        (D⟦(1 : ℤ)⟧).homologyπ i := by
  rw [D.liftCycles_shift_homologyπ _ _ _ _ (i + 1) (add_comm 1 i) (i + 1 + 1) (by simp)]
  conv_lhs => rw [← id_comp (D.homologyπ (i + 1)), assoc]
  refine congrArg (fun f => f ≫ D.homologyπ (i + 1) ≫ (shiftH D i (i + 1) rfl).inv) ?_
  rw [← cancel_mono (D.iCycles (i + 1)), id_comp, liftCycles_i, shiftFunctorObjXIso,
    XIsoOfEq_rfl, Iso.refl_hom]
  exact (comp_id _).symm

/-- 第16章 §16.2 の写像錐の連結射を同定する補題。
本文のコチェイン写像 `F` と隣接次数だけから、持ち上げの微分は正の符号で `H^j(F)` を与える。 -/
theorem delta_eq (i j : ℤ) (h : i + 1 = j) :
    (short F).δ i j h = (shiftH D i j h).hom ≫ homologyMap F j := by
  subst j
  rw [← cancel_epi (shiftH D i (i + 1) rfl).inv, Iso.inv_hom_id_assoc,
    ← cancel_epi (D.homologyπ (i + 1)), homologyπ_naturality, ← assoc,
    homologyπ_shiftH_inv, assoc]
  refine ((short F).δ_eq i (i + 1) rfl (D.iCycles (i + 1)) (shift_cycles D i)
    (D.iCycles (i + 1) ≫ (mappingCone.inl F).v (i + 1) i (by simp)) ?_
    (D.iCycles (i + 1) ≫ F.f (i + 1)) ?_ (i + 1 + 1) (by simp)).trans ?_
  · change (_ ≫ _) ≫ (mappingCone.fst F).1.v i (i + 1) rfl = _
    rw [assoc, mappingCone.inl_v_fst_v, comp_id]
  · change (_ ≫ _) ≫ (mappingCone.inr F).f (i + 1) =
      (_ ≫ _) ≫ (mappingCone F).d i (i + 1)
    rw [assoc, assoc, mappingCone.inl_v_d F (i + 1) i (i + 1 + 1) (by simp) (by simp),
      comp_sub, iCycles_d_assoc, zero_comp, sub_zero]
  · apply congrArg (fun f => f ≫ E.homologyπ (i + 1))
    rw [← cancel_mono (E.iCycles (i + 1)), cyclesMap_i]
    exact (sequence F).X₁.liftCycles_i _ _ _ _

end SHIGURE.Diagnostic.Cone
