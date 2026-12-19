import Formal.SHIGURE.Part5.Diagnostics.SpecifiedBase

/-!
# 第16章 §16.7　指定補正の存在と写像錐の類の零性

## Implementation notes

§16.2 の写像錐の次数 −1 の元を `Cone.prodEquiv` で対として読む。
最初からこの項を始域の次数 0 と同一視すると、比較先の微分によるずれが見えなくなる。
そこで整数次数複体のまま指定値との差を計算し、定理16.20 の非負性のうち
比較先の次数 −1 の零性だけを使って指定値との一致を導く。
-/

open CategoryTheory CategoryTheory.Limits CochainComplex

universe u

namespace SHIGURE.Diagnostic.Specified

variable {C D : CochainComplex (ModuleCat.{u} ℤ) ℤ} (F : C ⟶ D)
  (z : LinearMap.ker (C.d 1 2).hom) (b : D.X 0) (hb : D.d 0 1 b = F.f 1 z.val)

/-- 定理16.20 の `obstruction` の判定補題。閉元と適合する指定値を取り、負次数も許すと、
通常解の像と指定値との差が比較先の微分の像に入ることが必要十分になる。 -/
theorem obstruction_eq_zero_iff_exists :
    obstruction F z b hb = 0 ↔
      ∃ a : C.X 0, C.d 0 1 a = z.val ∧ b - F.f 0 a ∈ LinearMap.range (D.d (-1) 0).hom := by
  rw [obstruction_eq_classOf, classOf_eq_zero_iff]
  change (marked F z b hb).val ∈ LinearMap.range ((mappingCone F).d (-1) 0).hom ↔ _
  constructor
  · rintro ⟨w, hw⟩
    let y : D.X (-1) := (Cone.prodEquiv F (-1) w).1
    let a : C.X 0 := (Cone.prodEquiv F (-1) w).2
    have h := Cone.prodEquiv_d F (-1) w
    change Cone.prodEquiv F 0 ((mappingCone F).d (-1) 0 w) =
      (D.d (-1) 0 y + F.f 0 a, -C.d 0 1 a) at h
    change (mappingCone F).d (-1) 0 w = (marked F z b hb).val at hw
    rw [hw, marked_apply, eq_comm] at h
    refine ⟨a, ?_, y, ?_⟩
    · exact neg_injective (congrArg Prod.snd h)
    · exact eq_sub_iff_add_eq.mpr (congrArg Prod.fst h)
  · rintro ⟨a, ha, y, hy⟩
    refine ⟨(Cone.prodEquiv F (-1)).symm (y, a), ?_⟩
    apply (Cone.prodEquiv F 0).injective
    rw [marked_apply]
    have h := Cone.prodEquiv_d_symm F (-1) y a
    change _ = (D.d (-1) 0 y + F.f 0 a, -C.d 0 1 a) at h
    exact h.trans (Prod.ext (eq_sub_iff_add_eq.mp hy) (congrArg Neg.neg ha))

/-- 定理16.20 の存在判定。閉元と適合する指定値について、本文の非負性から得る
比較先の次数 −1 の零性のもとで、指定類の消滅は二つの式を満たす解の存在と同値である。 -/
theorem obstruction_eq_zero_iff (hD : IsZero (D.X (-1))) :
    obstruction F z b hb = 0 ↔ Nonempty (Solutions F z b) := by
  constructor
  · intro h
    obtain ⟨a, ha, y, hy⟩ := (obstruction_eq_zero_iff_exists F z b hb).mp h
    haveI : Subsingleton (D.X (-1)) := ModuleCat.isZero_iff_subsingleton.mp hD
    change D.d (-1) 0 y = b - F.f 0 a at hy
    rw [Subsingleton.elim y 0, map_zero] at hy
    exact ⟨⟨a, ha, (sub_eq_zero.mp hy.symm).symm⟩⟩
  · rintro ⟨a⟩
    exact (classOf_eq_zero_iff _ _ _).mpr ⟨_, solution_d F z b hb a⟩

end SHIGURE.Diagnostic.Specified
