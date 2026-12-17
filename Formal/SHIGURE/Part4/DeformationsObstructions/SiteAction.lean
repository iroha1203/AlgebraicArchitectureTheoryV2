import Formal.SHIGURE.Part4.DeformationsObstructions.SiteFiber
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteGlobal

/-! # The two actions on lifts in Theorem 12.13 -/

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

/-- Express translations using any given additive coordinates on the coefficients. -/
def action {G : Type*} [AddCommGroup G] (e : G ≃+ M.obj (op W))
    (h : Nonempty (Fiber π s)) : AddTorsor G (Fiber π s) where
  nonempty := h
  vadd a x := k.shift (e a) x
  zero_vadd x := by
    apply Subtype.ext
    change x.val + ι.app _ (e 0) = x.val
    rw [map_zero,map_zero,add_zero]
  add_vadd a b x := by
    apply Subtype.ext
    change x.val + ι.app _ (e (a+b)) = x.val + ι.app _ (e b) + ι.app _ (e a)
    rw [add_comm a b,map_add,map_add,add_assoc]
  vsub x y := e.symm (k.distance x y)
  vsub_vadd' x y := by
    change k.shift (e (e.symm _)) y = x
    rw [e.apply_symm_apply,k.shift_distance]
  vadd_vsub' a x := by
    change e.symm (k.distance (k.shift (e a) x) x) = a
    rw [k.distance_shift,e.symm_apply_apply]

/-- The native action of the sections of the kernel. -/
def torsor (h : Nonempty (Fiber π s)) : AddTorsor (M.obj (op W)) (Fiber π s) :=
  k.action (AddEquiv.refl _) h

/-- Translation is addition of the included section. -/
theorem translate (h : Nonempty (Fiber π s)) (a : M.obj (op W)) (x : Fiber π s) :
    ((k.torsor h).vadd a x).val = x.val + ι.app (op W) a := rfl

variable {J : GrothendieckTopology C}
  (hU : Sieve.ofArrows (fun i => (U i).left) (arrows U) ∈ J W)
  (hM : Presheaf.IsSheaf J (M ⋙ forget Ab))

/-- The same lifts form a torsor for degree-zero Čech cohomology. -/
def cechTorsor (h : Nonempty (Fiber π s)) : AddTorsor (H N M 0) (Fiber π s) :=
  k.action (global N M hU hM).symm h

/-- The Čech class of the restrictions acts by the original translation. -/
theorem cech_translate (h : Nonempty (Fiber π s)) (a : M.obj (op W)) (x : Fiber π s) :
    (k.cechTorsor N hU hM h).vadd (global N M hU hM a) x = k.shift a x := by
  change k.shift ((global N M hU hM).symm (global N M hU hM a)) x = _
  rw [AddEquiv.symm_apply_apply]

end Kernel

end SHIGURE.SiteCech
