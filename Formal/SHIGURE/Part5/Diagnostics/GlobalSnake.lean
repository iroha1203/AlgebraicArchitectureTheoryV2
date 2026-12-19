import Formal.SHIGURE.Part5.Diagnostics.GlobalSquare

/-!
# 定理16.25　蛇の補題の各射

## Implementation notes

定理16.25 の二つの短完全列の比較を一般に扱う。右の比較 p が単射なので、蛇の補題の連結射の始域は零。核の比較と余核の列の各射を直接構成して式(16.25a) の代表元を追う。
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

/-- 定理16.25 の蛇の列で左端の核から大域比較の核へ送る。 -/
def onKer : ker q →ₗ[k] ker u :=
  (j.comp q.ker.subtype).codRestrict u.ker fun x => by
    change u (j x) = 0
    rw [a,show q x = 0 from x.property,map_zero]

/-- 定理16.25 の核の間の写像は j の制限。 -/
theorem onKer_val (x : ker q) : (onKer j j' q u a x).val = j x := rfl

/-- 定理16.25 の蛇の列で左から中央への余核の射。 -/
def onLeft : Coker q →ₗ[k] Coker u :=
  q.range.mapQ u.range j' (by
    rintro _ ⟨x,rfl⟩
    exact ⟨j x,a x⟩)

/-- 定理16.25 の左の余核の射を代表元で計算する。 -/
theorem onLeft_mk (x : D) :
    onLeft j j' q u a (Submodule.Quotient.mk x) = Submodule.Quotient.mk (j' x) := rfl

/-- 定理16.25 の蛇の列で中央から右への余核の射。 -/
def onRight : Coker u →ₗ[k] Coker p :=
  u.range.mapQ p.range t' (by
    rintro _ ⟨x,rfl⟩
    exact ⟨t x,b x⟩)

/-- 定理16.25 の右の余核の射を代表元で計算する。 -/
theorem onRight_mk (x : E) :
    onRight t t' u p b (Submodule.Quotient.mk x) = Submodule.Quotient.mk (t' x) := rfl

end Snake

end Global

end SHIGURE.Diagnostic.Gluing
