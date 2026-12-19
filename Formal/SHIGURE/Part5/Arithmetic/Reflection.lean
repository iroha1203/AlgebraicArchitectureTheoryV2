import Formal.SHIGURE.Part5.Diagnostics.CellHomology

/-!
# 定理16.29　指定比較の整数核とその像

## Implementation notes

核と像の計算は定義16.1 の任意の可換環で成立し、整数基底を取るときに係数を整数に戻す。行列の基底を固定する前に、元の複体の対からなる核を作る。第一座標だけを取ると比較後の原始元が失われるので、写像錐への対応でも同じ対を使う。
-/

open CategoryTheory HomologicalComplex
universe u v
noncomputable section
namespace SHIGURE.IntegerRegulator.Reflection
open SHIGURE.Diagnostic
variable {R : Type v} [CommRing R] {C D : CochainComplex (ModuleCat.{u} R) ℤ} (F : C ⟶ D) (n : ℤ)

/-- 定理16.29 の M の基底表示前の整数線形写像。比較は入力 F そのもの。 -/
def block : C.X n × D.X (n-1) →ₗ[R] C.X (n+1) × D.X n where
  toFun x := ((C.d n (n+1)).hom x.1, (F.f n).hom x.1 - (D.d (n-1) n).hom x.2)
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, map_add, add_sub_add_comm, Prod.mk_add_mk]
  map_smul' r x := by
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, map_smul, smul_sub, Prod.smul_mk]

/-- 定理16.29 の整数行列の作用。 -/
theorem block_apply (x : C.X n × D.X (n-1)) :
    block F n x = ((C.d n (n+1)).hom x.1,
      (F.f n).hom x.1 - (D.d (n-1) n).hom x.2) := rfl

/-- 定理16.29 の整数核の条件は閉元と比較後の原始元の二等式。 -/
theorem mem_ker_block (x : C.X n × D.X (n-1)) :
    x ∈ (block F n).ker ↔ (C.d n (n+1)).hom x.1 = 0 ∧
      (F.f n).hom x.1 = (D.d (n-1) n).hom x.2 := by
  rw [LinearMap.mem_ker, block_apply, Prod.mk_eq_zero, sub_eq_zero]

/-- 定理16.29 の整数核から閉元への射。 -/
def first : (block F n).ker →ₗ[R] LinearMap.ker (C.d n (n+1)).hom :=
  ((LinearMap.fst R (C.X n) (D.X (n-1))).comp (block F n).ker.subtype).codRestrict
    (LinearMap.ker (C.d n (n+1)).hom)
    fun x => ((mem_ker_block F n x.val).mp x.property).1

/-- 定理16.29 の閉元は核の第一座標である。 -/
theorem first_val (x : (block F n).ker) : (first F n x).val = x.val.1 := rfl

/-- 定理16.29 の核の整数基底で検査する類を与える準同型。 -/
def obstruction := (classOf C n).comp (first F n)

/-- 定理16.29 の核からの像の計算式。 -/
theorem obstruction_apply (x : (block F n).ker) :
    obstruction F n x = classOf C n (first F n x) := rfl

/-- 定理16.29 の条件1。全整数閉元について指定比較での零性反映を課す。 -/
def Reflects : Prop :=
  ∀ z : LinearMap.ker (C.d n (n+1)).hom,
    (homologyMap F n).hom (classOf C n z) = 0 → classOf C n z = 0

end SHIGURE.IntegerRegulator.Reflection
