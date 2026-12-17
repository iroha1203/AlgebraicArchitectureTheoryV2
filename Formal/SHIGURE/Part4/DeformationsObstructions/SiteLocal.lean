import Formal.SHIGURE.Part4.DeformationsObstructions.SiteKernel
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteComplex

/-! # Extracting the differences in formula (12.7) -/

noncomputable section
namespace SHIGURE.SiteCech
open CategoryTheory CategoryTheory.Limits
universe u v w t
variable {C : Type u} [Category.{v} C] {W : C} {I : Type w} (U : I → Over W)
  {n m l : ℕ}
open Opposite Nerve
variable {U} (N : Nerve U) {M E Q : Cᵒᵖ ⥤ Ab.{t}}
variable {ι : M ⟶ E} {π : E ⟶ Q} {s : Q.obj (op W)}
namespace Kernel
variable (k : Kernel ι π)

/-- Local lifts of the single specified section on the given cover. -/
abbrev Choices (U : I → Over W) (π : E ⟶ Q) (s : Q.obj (op W)) :=
  {x : Entries (U := U) E // push π x = localize Q s}

variable (x : Choices U π s)

/-- The difference of the lifts is killed by the projection on every product. -/
theorem killed : act N π 1 (delta N E 0 (encode N E x.val)) = 0 := by
  rw [← delta_act,← encode_push,x.property,local_closed]

/-- The unique cochain of coefficients whose image is this difference. -/
def gap : Cochains N M 1 :=
  (k.recover N _ (killed N x)).choose

/-- The cochain equation before taking classes. -/
theorem image : act N ι 1 (k.gap N x) = delta N E 0 (encode N E x.val) :=
  (k.recover N _ (killed N x)).choose_spec.1

/-- The component formula on each ordered pair, including repeated indices. -/
theorem pair_value (p : Fin 2 → I) :
    ι.app (op (N.obj p).left) (k.gap N x p) =
      E.map (N.proj p 1).left.op (x.val (p 1)) -
      E.map (N.proj p 0).left.op (x.val (p 0)) :=
  (congrFun (k.image N x) p).trans (difference N E x.val p)

/-- Every triple has zero alternating restriction. -/
theorem closed : delta N M 1 (k.gap N x) = 0 := by
  apply k.injective N 2
  rw [← delta_act,k.image,square,map_zero]

/-- The actual closed representative in the coefficient complex. -/
def cocycle : (delta N M 1).ker := ⟨_,k.closed N x⟩

end Kernel

end SHIGURE.SiteCech
