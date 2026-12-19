import Formal.SHIGURE.Part5.Diagnostics.ConeProduct
import Formal.SHIGURE.Part5.Diagnostics.CellHomology

/-!
# 定理16.20　指定した値と不一致の写像錐での類

## Implementation notes

アーベル群を整数加群として扱う。解集合には元の二つの方程式を使い、指定類は§16.2 と同じ写像錐で定義する。
-/

open CategoryTheory CategoryTheory.Limits CochainComplex
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Specified
variable {C D : CochainComplex (ModuleCat.{u} ℤ) ℤ} (F : C ⟶ D)
  (z : LinearMap.ker (C.d 1 2).hom) (b : D.X 0)
  (hb : D.d 0 1 b = F.f 1 z.val)

/-- 定理16.20 の全ての指定解。閉元 z と指定値 b の両方の条件を課す。 -/
abbrev Solutions := {a : C.X 0 // C.d 0 1 a = z.val ∧ F.f 0 a = b}

/-- 定理16.20 の対は、閉性と指定値の適合式によって写像錐の閉元となる。 -/
def marked (hb : D.d 0 1 b = F.f 1 z.val) :
    LinearMap.ker ((mappingCone F).d 0 1).hom :=
  ⟨(Cone.prodEquiv F 0).symm (b,-z.val), by
    rw [LinearMap.mem_ker]
    apply (Cone.prodEquiv F 1).injective
    rw [map_zero]
    have h := Cone.prodEquiv_d_symm F 0 b (-z.val)
    change _ = (D.d 0 1 b + F.f 1 (-z.val),-C.d 1 2 (-z.val)) at h
    rw [hb,map_neg,map_neg,show C.d 1 2 z.val = 0 from z.property,add_neg_cancel,
      neg_zero, neg_zero] at h
    exact h⟩

/-- 定理16.20 の閉元の二成分は指定値と不一致の負。 -/
theorem marked_apply :
    Cone.prodEquiv F 0 (marked F z b hb).val = (b,-z.val) :=
  LinearEquiv.apply_symm_apply _ _

/-- 定理16.20 の指定解の存在判定に用いる類。 -/
def obstruction := classOf (mappingCone F) 0 (marked F z b hb)

/-- 定理16.20 の指定類を適合式から作った閉代表の類として読む。 -/
theorem obstruction_eq_classOf :
    obstruction F z b hb = classOf (mappingCone F) 0 (marked F z b hb) := rfl

/-- 定理16.20 の指定解から得る次数 −1 の原像の微分。 -/
theorem solution_d (a : Solutions F z b) :
    (mappingCone F).d (-1) 0 ((Cone.prodEquiv F (-1)).symm (0,a.val)) =
      (marked F z b hb).val := by
  apply (Cone.prodEquiv F 0).injective
  rw [marked_apply]
  have h := Cone.prodEquiv_d_symm F (-1) 0 (by exact a.val)
  change _ = (D.d (-1) 0 0 + F.f 0 a.val,-C.d 0 1 a.val) at h
  rw [map_zero,zero_add,a.property.2,a.property.1] at h
  exact h

end SHIGURE.Diagnostic.Specified
