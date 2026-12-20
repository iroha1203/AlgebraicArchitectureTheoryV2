import Formal.SHIGURE.Part5.Spectral.FrameMatrix
import Formal.SHIGURE.Part5.Geometry.ScalarGlue
import Mathlib.Algebra.Polynomial.OfFn

/-!
# 構成D.7・16.31　局所行列の特性多項式の貼り合わせ

## Implementation notes

構成D.7 の固定階数を使い、構造層の切断として最初の `n + 1` 個の係数を
貼り合わせて `Polynomial.ofFn` で多項式に戻す。任意の開被覆では局所多項式の
次数に一様な上限があるとは限らないため、この上限を行列の大きさから得る。
空の開集合でも使えるように、次数の等式が必要な箇所だけ零環の場合を分ける。
-/

open CategoryTheory.Limits AlgebraicGeometry

namespace SHIGURE.Diagnostic.Spectral

universe u v
variable {B : Scheme.{u}} {n : ℕ}

/-- 定理D.8 の多項式の引き戻しを比較する補題。
開被覆の各部分における係数環の写像による像の一致を仮定する。 -/
theorem polynomial_ext_of_openCover (𝒰 : Scheme.OpenCover.{v} B) {p q : Polynomial Γ(B, ⊤)}
    (agree : ∀ i, p.map (𝒰.f i).appTop.hom = q.map (𝒰.f i).appTop.hom) : p = q := by
  apply Polynomial.ext
  intro k
  apply Scheme.OpenCover.ext_elem (U := ⊤) _ _ 𝒰
  intro i
  have h := Polynomial.ext_iff.mp (agree i) k
  rw [Polynomial.coeff_map, Polynomial.coeff_map] at h
  exact h

/-- 構成D.7 の固定階数が与える特性多項式の次数上限と最高次の係数。
局所切断環に使うため可換環だけを仮定する。 -/
private theorem charpoly_coeff_bounds {R : Type u} [CommRing R] (M : Matrix (Fin n) (Fin n) R) :
    M.charpoly.coeff n = 1 ∧ ∀ k, n < k → M.charpoly.coeff k = 0 := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  have hd : M.charpoly.natDegree = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  refine ⟨?_, fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt hk)⟩
  simpa only [hd] using M.charpoly_monic.coeff_natDegree

/-- 構成D.7・16.31 の局所フレームにおける特性多項式を大域化する補題。
固定階数の局所行列を開被覆上で与え、フレーム変更に対する共役不変性から
得られる重なり上の特性多項式の一致を仮定する。 -/
theorem exists_glue_charpoly (𝒰 : Scheme.OpenCover.{v} B)
    (M : ∀ i, Matrix (Fin n) (Fin n) Γ(𝒰.X i, ⊤))
    (agree : ∀ i j, (M i).charpoly.map (pullback.fst (𝒰.f i) (𝒰.f j)).appTop.hom =
      (M j).charpoly.map (pullback.snd (𝒰.f i) (𝒰.f j)).appTop.hom) :
    ∃ p : Polynomial Γ(B, ⊤), p.Monic ∧ ∀ i, p.map (𝒰.f i).appTop.hom = (M i).charpoly := by
  classical
  let f (i : 𝒰.I₀) (k : Fin (n + 1)) (_ : Unit) := (M i).charpoly.coeff k.val
  have compat : ∀ i j k s, (pullback.fst (𝒰.f i) (𝒰.f j)).appTop (f i k s) =
      (pullback.snd (𝒰.f i) (𝒰.f j)).appTop (f j k s) := by
    intro i j k s
    have h := Polynomial.ext_iff.mp (agree i j) k.val
    rw [Polynomial.coeff_map, Polynomial.coeff_map] at h
    exact h
  obtain ⟨a, ha⟩ := (Scalar.existsUnique_glue_readings 𝒰 f compat).exists
  let p := Polynomial.ofFn (n + 1) (fun k => a k ())
  have hp (i : 𝒰.I₀) : p.map (𝒰.f i).appTop.hom = (M i).charpoly := by
    apply Polynomial.ext
    intro k
    rw [Polynomial.coeff_map]
    rcases lt_or_ge k (n + 1) with hk | hk
    · rw [Polynomial.ofFn_coeff_eq_val_of_lt _ hk]
      exact ha i ⟨k, hk⟩ ()
    · rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ hk, map_zero]
      exact ((charpoly_coeff_bounds (M i)).2 k hk).symm
  refine ⟨p, Polynomial.monic_of_natDegree_le_of_coeff_eq_one n ?_ ?_, hp⟩
  · exact Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (Nat.succ_pos n) _)
  · apply Scheme.OpenCover.ext_elem (U := ⊤) _ _ 𝒰
    intro i
    change (𝒰.f i).appTop.hom (p.coeff n) = (𝒰.f i).appTop.hom 1
    rw [← Polynomial.coeff_map, hp, map_one]
    exact (charpoly_coeff_bounds (M i)).1

end SHIGURE.Diagnostic.Spectral
