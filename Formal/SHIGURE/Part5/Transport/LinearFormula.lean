import Formal.SHIGURE.Part5.Transport.FlatDomains
import Formal.SHIGURE.Part5.Transport.ValueComposition
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# 第14章 §14.6　線形式で指定した定義域

Implementation notes. 自由変数の加群で式を添字付け、束縛変数を右に追加する。
有限直積全体を一つの加群にまとめると、異なる型の変数と空の組も扱える。
係数変更後の解釈は各原始写像を移してから計算する。外側の自由変数を各座標に
分配する比較には `TensorProduct.piRight` を用いる。
-/

noncomputable section
namespace SHIGURE.LinearDomain
open scoped TensorProduct

universe u
variable {R : Type u} [CommRing R]

/-- 命題14.16 の線形等式、有限連言、線形変数の存在量化。 -/
inductive Formula : ModuleCat.{u} R → Type (u+1) where
  /-- 左右二つの線形項の等式。 -/
  | equal {M N : ModuleCat.{u} R} (f g : M →ₗ[R] N) : Formula M
  /-- 同じ自由変数に関する空の場合を含む有限連言。 -/
  | allOf {M : ModuleCat.{u} R} {ι : Type u} [Finite ι] (p : ι → Formula M) : Formula M
  /-- 右の成分を束縛し、左に自由変数を残す。 -/
  | existsIn {M : ModuleCat.{u} R} (W : ModuleCat.{u} R)
      (p : Formula (ModuleCat.of R (M × W))) : Formula M

namespace Formula
variable {M : ModuleCat.{u} R} (S : Type u) [CommRing S] [Algebra R S]

/-- 命題14.16 の元の係数での解部分加群。 -/
def solutions : {M : ModuleCat.{u} R} → Formula M → Submodule R M
  | _, .equal f g => LinearMap.ker (f - g)
  | _, @Formula.allOf _ _ _ ι _ p => ⨅ i : ι, solutions (p i)
  | M, .existsIn W p => (solutions p).map (LinearMap.fst R M W)

/-- 線形等式の解は左右の項が一致する入力。 -/
theorem mem_equal_iff {N : ModuleCat.{u} R} (f g : M →ₗ[R] N) (x : M) :
    x ∈ (equal (N := N) (M := M) f g).solutions ↔ f x = g x := by
  rw [solutions, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]

/-- 有限連言の解は各項を同時に満たす入力。 -/
theorem mem_allOf_iff {ι : Type u} [Finite ι] (p : ι → Formula M) (x : M) :
    x ∈ (allOf p).solutions ↔ ∀ i, x ∈ (p i).solutions := by
  rw [solutions, Submodule.mem_iInf]

/-- 量化した式の解には元の式を満たす束縛変数の値が存在する。 -/
theorem mem_existsIn_iff (W : ModuleCat.{u} R)
    (p : Formula (ModuleCat.of R (M × W))) (x : M) :
    x ∈ (existsIn W p).solutions ↔ ∃ w : W, (x, w) ∈ p.solutions := by
  rw [solutions]
  constructor
  · rintro ⟨⟨y, w⟩, h, he⟩
    change y = x at he
    subst y
    exact ⟨w, h⟩
  · rintro ⟨w, h⟩
    exact ⟨(x, w), h, rfl⟩

/-- 命題14.16 の変更後の式の解。等式ごとに係数を送り、連言と量化を再計算する。 -/
def extended : {M : ModuleCat.{u} R} → Formula M → Submodule S (S ⊗[R] M)
  | _, .equal f g => LinearMap.ker (f.baseChange S - g.baseChange S)
  | _, @Formula.allOf _ _ _ ι _ p => ⨅ i : ι, extended (p i)
  | M, .existsIn W p => (extended p).map ((LinearMap.fst R M W).baseChange S)

/-- 量化に用いる変更後の射影は、直積の比較同型の下で実際の第一射影になる。 -/
theorem mem_extended_existsIn_iff (W : ModuleCat.{u} R)
    (p : Formula (ModuleCat.of R (M × W))) (x : S ⊗[R] M) :
    x ∈ extended S (existsIn W p) ↔
      ∃ w : S ⊗[R] W, (x, w) ∈ (extended S p).map
        (TensorProduct.prodRight R S S M W).toLinearMap := by
  let e := TensorProduct.prodRight R S S M W
  have hf : (LinearMap.fst R M W).baseChange S =
      (LinearMap.fst S _ _).comp e.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro s m
    rfl
  rw [extended, hf, Submodule.map_comp]
  constructor
  · rintro ⟨⟨y, w⟩, h, he⟩
    change y = x at he
    subst y
    exact ⟨w, h⟩
  · rintro ⟨w, h⟩
    exact ⟨(x, w), h, rfl⟩

/-- 命題14.16。線形式の構成に沿って平坦変更と解の交換を示す。 -/
theorem solutions_baseChange [Module.Flat R S] (p : Formula M) :
    p.solutions.baseChange S = p.extended S := by
  induction p with
  | equal f g => rw [solutions, extended, ← ker_baseChange, LinearMap.baseChange_sub]
  | allOf p ih => simp only [solutions, extended, baseChange_iInf, ih]
  | existsIn W p ih => rw [solutions, extended, baseChange_map, ih]

/-- 有限個の自由変数の各座標へ分配した解は、元の解の純テンソルが生成する。 -/
theorem extended_coordinates [Module.Flat R S] {ι : Type u} [Fintype ι] [DecidableEq ι]
    (X : ι → ModuleCat.{u} R) (p : Formula (ModuleCat.of R (∀ i, X i))) :
    (p.extended S).map (TensorProduct.piRight R S S (fun i => X i)).toLinearMap =
      Submodule.span S ((fun x : ∀ i, X i => fun i => (1 : S) ⊗ₜ[R] x i) ''
        (p.solutions : Set (∀ i, X i))) := by
  rw [← solutions_baseChange, Submodule.baseChange_eq_span, Submodule.map_span]
  change Submodule.span S (_ '' (TensorProduct.mk R S _ 1 '' _)) = _
  rw [Set.image_image]
  rfl

/-- 命題14.16。式で指定した定義域を比較すると、制限した原始値も一致する。 -/
theorem value_on_extended [Module.Flat R S] (p : Formula M)
    {N : Type u} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (x : p.extended S) :
    flatValue S p.solutions (f.domRestrict p.solutions)
      ((LinearEquiv.ofEq _ _ (p.solutions_baseChange S)).symm x) = f.baseChange S x.val := by
  rw [flatValue_domRestrict]
  rfl

end Formula
end SHIGURE.LinearDomain
