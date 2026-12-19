import Formal.SHIGURE.Part5.Diagnostics.GlobalLift

/-!
# 定理16.25　蛇の列の中間三箇所

## Implementation notes

第二射を部分空間への制限として作ったので、部分空間への包含と商への射影を用いた加群の蛇の補題を実際の核・余核で適用できる。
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

include ht hj' in
/-- 定理16.25 の蛇の列で中央の核での完全性。 -/
theorem exact_second : Function.Exact (onKer j j' q u a) (onSecond t t' u p b) := by
  intro x
  constructor
  · intro h
    obtain ⟨y,hy⟩ := (ht x.val).mp (congrArg Subtype.val h)
    have he : q y = 0 := hj' (by rw [← a,hy, map_zero]; exact x.property)
    exact ⟨⟨y,he⟩,Subtype.ext hy⟩
  · rintro ⟨y,rfl⟩
    exact Subtype.ext ((ht _).mpr ⟨y.val,rfl⟩)

/-- 定理16.25 の蛇の列で右端の核での完全性。 -/
theorem exact_connecting : Function.Exact (onSecond t t' u p b)
    (connecting j t j' t' q u p ht et hj' ht' a b) :=
  SnakeLemma.exact_δ'_right q u p j t ht j' t' ht'
    (LinearMap.ext fun x => (a x).symm) (LinearMap.ext fun x => (b x).symm)
    _ (exact_subtype_ker_map u) _ (exact_subtype_ker_map p) _ (exact_map_mkQ_range q)
    et hj' _ rfl Subtype.val_injective

/-- 定理16.25 の蛇の列で左端の余核での完全性。 -/
theorem connecting_exact : Function.Exact (connecting j t j' t' q u p ht et hj' ht' a b)
    (onLeft j j' q u a) :=
  SnakeLemma.exact_δ'_left q u p j t ht j' t' ht'
    (LinearMap.ext fun x => (a x).symm) (LinearMap.ext fun x => (b x).symm)
    _ (exact_subtype_ker_map p) _ (exact_map_mkQ_range q) _ (exact_map_mkQ_range u)
    et hj' _ rfl (Submodule.mkQ_surjective _)

end Snake

end Global

end SHIGURE.Diagnostic.Gluing
