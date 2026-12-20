import Formal.SHIGURE.Part5.Diagnostics.LawSum
import Formal.SHIGURE.Part5.Diagnostics.CellComplex

/-!
# 定理20.13　Law 値の各ラベルと一次コホモロジーの分解

## Implementation notes

定義16.1 の座標に戻り、閉元を各可視セル系へ射影する。成分表示を
定義16.1 のコホモロジーそのものからの線形同値にすると、命題16.2 の射に加え
定理16.22 の双対ホモトピー同値も同じ方法で扱える。
-/

namespace SHIGURE.LawSupport

open Diagnostic
universe i u r
noncomputable section
variable {I : Type i} (K : I → Cells.{u}) (k : Type r) [Field k]

/-- 定理20.13 の各発生ラベルを取り出す一次の閉元の射影。 -/
def projectCycle (l : I) :
    LinearMap.ker ((Family.complex K k).d 1 (1 + 1)).hom →ₗ[k]
      LinearMap.ker (((K l).cochains k).d 1 (1 + 1)).hom where
  toFun z := ⟨z.val l, by
    have hz := z.property
    rw [LinearMap.mem_ker] at hz ⊢
    change ((Family.complex K k).d 1 2).hom z.val = 0 at hz
    change (((K l).cochains k).d 1 2).hom (z.val l) = 0
    rw [Family.complex_d_one] at hz
    rw [Cells.cochains_d_one]
    exact congrFun hz l⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 閉元の射影は辺関数の成分を読む。 -/
theorem projectCycle_val (l : I) (z : LinearMap.ker ((Family.complex K k).d 1 (1 + 1)).hom) :
    (projectCycle K k l z).val = z.val l := rfl

/-- 定理20.13 の一つの閉元から各発生ラベルの類を得る写像。 -/
def classes :
    LinearMap.ker ((Family.complex K k).d 1 (1 + 1)).hom →ₗ[k]
      (∀ i, ((K i).cochains k).homology 1) :=
  LinearMap.pi fun i => (classOf _ 1).comp (projectCycle K k i)

/-- 定理20.13 の全ラベルの類は一つの閉元から同時に得られる。 -/
theorem classes_surjective : Function.Surjective (classes K k) := by
  intro y
  choose z hz using fun l => classOf_surjective ((K l).cochains k) 1 (y l)
  refine ⟨⟨fun l => (z l).val, ?_⟩, funext hz⟩
  rw [LinearMap.mem_ker]
  change ((Family.complex K k).d 1 2).hom _ = 0
  rw [Family.complex_d_one]
  funext l
  have h := (z l).property
  rw [LinearMap.mem_ker] at h
  change (((K l).cochains k).d 1 2).hom _ = 0 at h
  rw [Cells.cochains_d_one] at h
  exact h

/-- 定理20.13 の成分が零となる条件を個々の頂点関数で表す。 -/
theorem class_zero_iff (z : LinearMap.ker ((Family.complex K k).d 1 (1 + 1)).hom) (l : I) :
    classes K k z l = 0 ↔ ∃ x, (K l).d0 k x = z.val l := by
  change classOf _ 1 (projectCycle K k l z) = 0 ↔ _
  rw [classOf_eq_zero_iff]
  change z.val l ∈ LinearMap.range (((K l).cochains k).d 0 1).hom ↔ _
  rw [Cells.cochains_d_zero]
  rfl

/-- 定理20.13 の全成分で零になる閉元は一つの頂点関数族の微分であり、逆も成り立つ。 -/
theorem classes_kernel :
    LinearMap.ker (classOf (Family.complex K k) 1) = LinearMap.ker (classes K k) := by
  ext z
  rw [LinearMap.mem_ker, classOf_eq_zero_iff, LinearMap.mem_ker]
  change z.val ∈ LinearMap.range ((Family.complex K k).d 0 1).hom ↔ _
  rw [Family.complex_d_zero]
  constructor
  · rintro ⟨x, hx⟩
    exact funext fun l => (class_zero_iff K k z l).mpr ⟨x l, congrFun hx l⟩
  · intro hz
    choose x hx using fun l => (class_zero_iff K k z l).mp (congrFun hz l)
    exact ⟨x, funext hx⟩

/-- 定理20.13 の一次コホモロジーの各発生ラベルによる座標分解。 -/
def h1Equiv : (Family.complex K k).homology 1 ≃ₗ[k] (∀ i, ((K i).cochains k).homology 1) :=
  ((classOf _ 1).quotKerEquivOfSurjective (classOf_surjective _ _)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (classes_kernel K k) ≪≫ₗ
    (classes K k).quotKerEquivOfSurjective (classes_surjective K k)

/-- 定理20.13 の座標同型は閉元の各ラベルの類を返す。 -/
theorem h1Equiv_classOf (z : LinearMap.ker ((Family.complex K k).d 1 (1 + 1)).hom) (l : I) :
    h1Equiv K k (classOf _ 1 z) l = classOf _ 1 (projectCycle K k l z) := by
  simp only [h1Equiv, LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

end
end SHIGURE.LawSupport
