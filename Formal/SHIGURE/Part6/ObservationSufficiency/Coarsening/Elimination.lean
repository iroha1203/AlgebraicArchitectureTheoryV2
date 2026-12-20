import Formal.SHIGURE.Part6.IntegerSmithNormalForm.FieldPivot
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Solve
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# 構成20.8　有理数上の掃き出しによる余核の座標と同型判定

## Implementation notes

補題21.24 の体上の消去手続きは各ピボットを 1 にする。行変換後の末尾を
余核の座標とし、逆行変換でその代表を返す。階数を非計算的に求める方法では、
比較行列の列を計算するための代表が得られない。行数・列数が零の場合も含む。
-/

namespace SHIGURE.Coarsening.Elimination

open Smith Matrix

variable {m n : ℕ} {A : Mat ℚ m n} (f : Form (fieldStrategy ℚ).toArithmetic A)

/-- 構成20.8 の余核の座標。消去で得た可逆行変換の後、非ピボット行を読む。 -/
def coordinates : (Fin m → ℚ) →ₗ[ℚ] (Fin (m - f.diag.rank) → ℚ) where
  toFun b := suffix f.diag.rows (f.change.left.val *ᵥ b)
  map_add' x y := by rw [Matrix.mulVec_add]; rfl
  map_smul' c x := by rw [Matrix.mulVec_smul]; rfl

/-- 構成20.8 の余核の基底に対する代表。先頭を零で補い、行変換を戻す。 -/
def representative (z : Fin (m - f.diag.rank) → ℚ) : Fin m → ℚ :=
  f.change.left.inv *ᵥ assemble f.diag.rows 0 z

/-- `representative` は末尾座標の右逆である。 -/
theorem coordinates_representative (z : Fin (m - f.diag.rank) → ℚ) :
    coordinates f (representative f z) = z := by
  change suffix _ (f.change.left.val *ᵥ (f.change.left.inv *ᵥ assemble _ _ z)) = z
  rw [Matrix.mulVec_mulVec, f.change.left.val_inv, Matrix.one_mulVec, suffix_assemble]

/-- 構成20.8 の消去後の座標が消える必要十分条件は元の行列の像への所属。 -/
theorem coordinates_zero (b : Fin m → ℚ) :
    coordinates f b = 0 ↔ ∃ x, A *ᵥ x = b := by
  rw [f.exists_iff, f.consistent_iff]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · have he : f.diag.entries i = 1 := f.diag.normal i
      rw [he]
      exact one_dvd _
    · let j : Fin (m - f.diag.rank) := ⟨i.val - f.diag.rank, by omega⟩
      have he : trailing f.diag.rows j = i := Fin.ext (Nat.add_sub_of_le hi)
      rw [← he]
      exact congrFun h j
  · intro h
    funext j
    exact h.2 (trailing f.diag.rows j) (by simp)

/-- 構成20.8 の比較行列の核が消える条件。自由座標に二通りの値を与えると
列にピボットが足りない場合の異なる二つの解が得られる。 -/
theorem injective_iff :
    Function.Injective (fun x => A *ᵥ x) ↔ f.diag.rank = n := by
  constructor
  · intro h
    have hc : f.Consistent 0 := (f.exists_iff 0).mp ⟨0, Matrix.mulVec_zero _⟩
    have he := h ((f.solution_spec 0 hc 0).trans (f.solution_spec 0 hc (fun _ => 1)).symm)
    have ht := f.solution_injective 0 he
    by_contra hn
    have hle := f.diag.cols
    exact zero_ne_one (congrFun ht ⟨0, by omega⟩)
  · intro h x y hxy
    obtain ⟨_, t, rfl⟩ := (f.solve_iff (A *ᵥ y) x).mp hxy
    obtain ⟨_, u, hu⟩ := (f.solve_iff (A *ᵥ y) y).mp rfl
    have he : t = u := by
      funext i
      exact (show False by have hi := i.isLt; omega).elim
    exact (congrArg _ he).trans hu.symm

/-- 構成20.8 の比較行列の余核が消える条件。非ピボット行があれば
そこに 1 を置いて `representative` を使うと像の外の元が得られる。 -/
theorem surjective_iff :
    Function.Surjective (fun x => A *ᵥ x) ↔ f.diag.rank = m := by
  constructor
  · intro h
    let z : Fin (m - f.diag.rank) → ℚ := fun _ => 1
    have he := (coordinates_zero f _).mpr (h (representative f z))
    rw [coordinates_representative] at he
    by_contra hn
    have hle := f.diag.rows
    exact one_ne_zero (congrFun he ⟨0, by omega⟩)
  · intro h y
    apply (coordinates_zero f y).mp
    funext i
    exact (show False by have hi := i.isLt; omega).elim

/-- 構成20.8 の有理行列が同型かどうかを、計算された二つのピボット数条件で判定する。 -/
def decideBijective (A : Mat ℚ m n) : Decidable (Function.Bijective A.mulVec) :=
  decidable_of_iff _
    (and_congr (injective_iff (fieldForm A)) (surjective_iff (fieldForm A))).symm

end SHIGURE.Coarsening.Elimination
