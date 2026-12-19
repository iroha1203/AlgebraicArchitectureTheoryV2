import Formal.SHIGURE.Part5.Diagnostics.DefectSix

/-!
# 定理16.3　欠損の六項列の完全性

## Implementation notes

本文の有理係数の一次比較を、任意の体上で合成できる二つの線形写像に一般化する。
有限次元性は次元等式で初めて必要になる。各項の像と核の等式を部分空間のまま示し、
次元計算で直接書き換えられるようにする。特に余核での完全性は代表元を取り、
本文と同じ補正によって相殺写像の原像を構成する。
-/

namespace SHIGURE.Diagnostic.Defect

variable {K A B C : Type*} [Field K] [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
  (f : A →ₗ[K] B) (g : B →ₗ[K] C)

/-- 定理16.3 の先頭の単射性。本文の二つの比較から得る線形写像の核の包含を使う。 -/
theorem includeKer_injective : Function.Injective (includeKer f g) := by
  intro x y h
  apply Subtype.ext
  simpa only [includeKer_val] using congrArg Subtype.val h

/-- 定理16.3 の合成の核での完全性。本文の前段の比較を制限しても零になる条件は変わらない。 -/
theorem range_includeKer_eq_ker_restrictKer :
    (includeKer f g).range = (restrictKer f g).ker := by
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨y, rfl⟩
    exact Subtype.ext (LinearMap.mem_ker.mp y.property)
  · intro hx
    exact ⟨⟨x.val, LinearMap.mem_ker.mpr (congrArg Subtype.val hx)⟩, rfl⟩

/-- 定理16.3 の後段の核での完全性。本文の相殺写像が消す元を前段の比較で持ち上げる。 -/
theorem range_restrictKer_eq_ker_cancel :
    (restrictKer f g).range = (cancel f g).ker := by
  ext y
  rw [LinearMap.mem_ker, cancel_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, rfl⟩
  · rintro ⟨a, ha⟩
    have h : (g.comp f) a = 0 := by
      rw [LinearMap.comp_apply, ha]
      exact LinearMap.mem_ker.mp y.property
    exact ⟨⟨a, LinearMap.mem_ker.mpr h⟩, Subtype.ext ha⟩

/-- 定理16.3 の前段の余核での完全性。本文の比較で `g y = g (f a)` なら
`y - f a` が同じ類を表す後段の核の元になる。 -/
theorem range_cancel_eq_ker_push :
    (cancel f g).range = (push f g).ker := by
  ext q
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨y, rfl⟩
    rw [cancel_apply, push_apply, LinearMap.mem_ker.mp y.property, map_zero]
  · obtain ⟨y, rfl⟩ := f.range.mkQ_surjective q
    rw [push_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rintro ⟨a, ha⟩
    have h : g (y - f a) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr ha.symm
    refine ⟨⟨y - f a, LinearMap.mem_ker.mpr h⟩, ?_⟩
    change f.range.mkQ (y - f a) = f.range.mkQ y
    rw [map_sub, Submodule.mkQ_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero f.range).mpr (LinearMap.mem_range_self f a), sub_zero]

/-- 定理16.3 の合成の余核での完全性。本文の最後の射影は後段の比較の像の類を消す。 -/
theorem range_push_eq_ker_project :
    (push f g).range = (project f g).ker := by
  ext q
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨y, rfl⟩ := f.range.mkQ_surjective u
    rw [push_apply, project_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact LinearMap.mem_range_self g y
  · obtain ⟨z, rfl⟩ := (g.comp f).range.mkQ_surjective q
    rw [project_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rintro ⟨y, rfl⟩
    exact ⟨f.range.mkQ y, push_apply f g y⟩

/-- 定理16.3 の末尾の全射性。本文の後段の余核の代表元を合成の余核に移す。 -/
theorem project_surjective : Function.Surjective (project f g) := by
  intro q
  obtain ⟨z, rfl⟩ := g.range.mkQ_surjective q
  exact ⟨(g.comp f).range.mkQ z, project_apply f g z⟩

/-- 定理16.3 の六項列の完全性。本文の有理係数の二つの一次比較を含む、
任意の体上の合成可能な線形写像に対する主定理。 -/
theorem six_term_exact :
    Function.Injective (includeKer f g) ∧
    (includeKer f g).range = (restrictKer f g).ker ∧
    (restrictKer f g).range = (cancel f g).ker ∧
    (cancel f g).range = (push f g).ker ∧
    (push f g).range = (project f g).ker ∧
    Function.Surjective (project f g) :=
  ⟨includeKer_injective f g, range_includeKer_eq_ker_restrictKer f g,
    range_restrictKer_eq_ker_cancel f g, range_cancel_eq_ker_push f g,
    range_push_eq_ker_project f g, project_surjective f g⟩

end SHIGURE.Diagnostic.Defect
