import Formal.SHIGURE.Part5.Diagnostics.GlobalSnake

/-!
# 定理16.25　蛇の補題による大域核の同定

## Implementation notes

右の核が零になる場合の蛇の補題の左端を元で追う。二行のうち粗側の完全性と両行の左端の単射性で足りる。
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

include hj ht hj' b hp in
/-- 定理16.25 の核の比較は右端 p の単射性の下で全単射。 -/
theorem onKer_bijective : Function.Bijective (onKer j j' q u a) := by
  constructor
  · intro x y h
    exact Subtype.ext (hj (congrArg Subtype.val h))
  · intro x
    have hx : u x = 0 := x.property
    have he : t x = 0 := hp (by rw [b,hx,map_zero,map_zero])
    obtain ⟨y,hy⟩ := (ht _).mp he
    have hq : q y = 0 := hj' (by rw [← a,hy,hx,map_zero])
    exact ⟨⟨y,hq⟩,Subtype.ext hy⟩

/-- 式(16.25a) の核の同型。蛇の列の左端の逆を取る。 -/
def kernelEquiv : ker u ≃ₗ[k] ker q :=
  (LinearEquiv.ofBijective _ (onKer_bijective j t j' t' q u p hj ht hj' a b hp)).symm

/-- 式(16.25a) の同型の逆は連結射から得る j の制限。 -/
theorem kernelEquiv_symm_val (x : ker q) :
    ((kernelEquiv j t j' t' q u p hj ht hj' a b hp).symm x).val = j x := rfl

end Snake

end Global

end SHIGURE.Diagnostic.Gluing
