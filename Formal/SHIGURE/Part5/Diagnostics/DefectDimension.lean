import Formal.SHIGURE.Part5.Diagnostics.DefectExact

/-!
# 定理16.3　相殺による欠損の次元等式

## Implementation notes

第16章 §16.2 の有理係数の一次比較を含む、任意の体上の線形写像を扱う。
六項列の各射に次元定理を適用し、完全性で隣り合う像と核を同定する。
このため両式に現れる補正項は同じ相殺写像の階数となり、次元の差を取らずに
自然数の等式として計算できる。有限次元性は各式に必要な空間だけに課す。
-/

open Module

namespace SHIGURE.Diagnostic.Defect

variable {K A B C : Type*} [Field K] [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
  (f : A →ₗ[K] B) (g : B →ₗ[K] C)

/-- 定理16.3 の核の次元等式。本文の有限次元性のうち、二つの比較の始域に
対する仮定を使う。六項列の先頭の単射性と二箇所の完全性は定理16.3 の前半で得た。 -/
theorem finrank_ker_comp_add_rank [FiniteDimensional K A] [FiniteDimensional K B] :
    finrank K (g.comp f).ker + rank f g = finrank K f.ker + finrank K g.ker := by
  have h := (restrictKer f g).finrank_range_add_finrank_ker
  rw [← range_includeKer_eq_ker_restrictKer, LinearMap.finrank_range_of_inj
    (includeKer_injective f g), range_restrictKer_eq_ker_cancel] at h
  rw [← h, ← (cancel f g).finrank_range_add_finrank_ker, add_comm, ← add_assoc]
  exact add_comm _ _

/-- 定理16.3 の余核の次元等式。本文の有限次元性のうち、二つの比較の終域に
対する仮定を使う。六項列の末尾の全射性と二箇所の完全性は定理16.3 の前半で得た。 -/
theorem finrank_coker_comp_add_rank [FiniteDimensional K B] [FiniteDimensional K C] :
    finrank K (Coker (g.comp f)) + rank f g = finrank K (Coker f) + finrank K (Coker g) := by
  have h := (project f g).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (project_surjective f g), finrank_top,
    ← range_push_eq_ker_project] at h
  rw [← h, ← (push f g).finrank_range_add_finrank_ker, ← range_cancel_eq_ker_push, add_assoc]
  exact add_comm _ _

/-- 定理16.3 の欠損の次元対に対する合成則。§16.2 の有限次元の体係数の仮定の下で、
相殺写像の階数を用いて両成分を同時に計算する。 -/
theorem defect_comp_add_rank [FiniteDimensional K A] [FiniteDimensional K B]
    [FiniteDimensional K C] :
    (defect (g.comp f)).1 + rank f g = (defect f).1 + (defect g).1 ∧
    (defect (g.comp f)).2 + rank f g = (defect f).2 + (defect g).2 :=
  ⟨finrank_ker_comp_add_rank f g, finrank_coker_comp_add_rank f g⟩

end SHIGURE.Diagnostic.Defect
