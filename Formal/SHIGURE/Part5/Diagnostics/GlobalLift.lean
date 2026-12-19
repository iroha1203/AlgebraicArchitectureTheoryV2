import Formal.SHIGURE.Part5.Diagnostics.GlobalSnake
import Mathlib.Algebra.Module.SnakeLemma

/-!
# 定理16.25　蛇の連結射と持ち上げ

## Implementation notes

二行の完全性と二正方形だけで蛇の補題を適用する。右端の単射性を先に仮定して零写像を置くと、一般の比較での代表元の独立性を確認できないため、任意の持ち上げで値を求める。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
namespace Global
open LinearMap Defect
namespace Snake
variable {k A B C D E F : Type*} [Field k]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
    [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
    (j : A →ₗ[k] B) (t : B →ₗ[k] C) (j' : D →ₗ[k] E) (t' : E →ₗ[k] F)
    (q : A →ₗ[k] D) (u : B →ₗ[k] E) (p : C →ₗ[k] F)
    (hj : Function.Injective j) (ht : Function.Exact j t) (et : Function.Surjective t)
    (hj' : Function.Injective j') (ht' : Function.Exact j' t') (et' : Function.Surjective t')
    (a : ∀ x, u (j x) = j' (q x)) (b : ∀ x, p (t x) = t' (u x)) (hp : Function.Injective p)

/-- 定理16.25 の蛇の列で中央の核から右端の核へ送る第二射。 -/
def onSecond : ker u →ₗ[k] ker p :=
  (t.comp u.ker.subtype).codRestrict p.ker fun x => by
    change p (t x) = 0
    rw [b, show u x = 0 from x.property, map_zero]

/-- 定理16.25 の第二射は t の制限。 -/
theorem onSecond_val (x : ker u) : (onSecond t t' u p b x).val = t x := rfl

/-- 定理16.25 の蛇の連結射。粗側の全射と細側の単射を使用する。 -/
def connecting : ker p →ₗ[k] Coker q :=
  SnakeLemma.δ' q u p j t ht j' t' ht'
    (LinearMap.ext fun x => (a x).symm) (LinearMap.ext fun x => (b x).symm)
    _ (exact_subtype_ker_map p) _ (exact_map_mkQ_range q) et hj'

include hj' ht' b in
/-- 定理16.25 の右端の核の元を持ち上げると、細側で一意の原像がある。 -/
theorem unique_preimage (x : ker p) (y : B) (hy : t y = x.val) :
    ∃! z, j' z = u y := by
  obtain ⟨z,hz⟩ := (ht' (u y)).mp (by rw [← b,hy]; exact x.property)
  exact ⟨z,hz,fun _ h => hj' (h.trans hz.symm)⟩

/-- 定理16.25 の任意の持ち上げの公式。どの持ち上げからも同じ余核類を得る。 -/
theorem connecting_eq (x : ker p) (y : B) (hy : t y = x.val) (z : D) (hz : j' z = u y) :
    connecting j t j' t' q u p ht et hj' ht' a b x = Submodule.Quotient.mk z :=
  SnakeLemma.δ'_eq q u p j t ht j' t' ht'
    (LinearMap.ext fun x => (a x).symm) (LinearMap.ext fun x => (b x).symm)
    _ (exact_subtype_ker_map p) _ (exact_map_mkQ_range q) et hj' x y hy z hz

include hp in
/-- 定理16.25 の p が単射のとき、蛇の連結射は零。 -/
theorem connecting_zero : connecting j t j' t' q u p ht et hj' ht' a b = 0 := by
  apply LinearMap.ext
  intro x
  have h : x = 0 := Subtype.ext (hp (x.property.trans (map_zero p).symm))
  rw [h,map_zero,zero_apply]

end Snake

end Global

end SHIGURE.Diagnostic.Gluing
