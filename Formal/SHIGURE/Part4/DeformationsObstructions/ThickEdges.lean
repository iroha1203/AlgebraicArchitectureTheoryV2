import Formal.SHIGURE.Part4.DeformationsObstructions.ThickMove

/-! # Actual lifts of the prescribed family before imposing the laws (Section 12.4) -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
namespace Core
variable (P : Core.{u,v,w,t} k V) {x y z : V}
variable {B R : Type u} [CommRing B] [CommRing R] [Algebra k B] [Algebra k R]
  (π : B →ₐ[k] R)
universe r s
variable (K : Cells.{w,t,r,s} V)

namespace Source
variable {P π K} {c : (P.extend B).C2 K} (S : P.Source π K c)
variable [∀ x, Module.Free k (P.A x)]

/-- Actual lifted operations with their reduction condition at each edge. -/
abbrev Edges := ∀ e, Fiber π (P.ρ e) (S.original e)

/-- View a family of lifts as actual operations. -/
def forget (g : S.Edges) : P.Family B := fun e => (g e).val

/-- The reference lifts identify all possible choices with edge cochains. -/
def lifts : (P.tensor (Kernel π)).Values ≃ S.Edges :=
  Equiv.piCongrRight fun e => fiberIso π (S.lift e)

/-- Realization is the same translation as in the change formula for the defect. -/
theorem forget_lifts (h : (P.tensor (Kernel π)).Values) :
    S.forget (S.lifts h) = S.changeBy h := rfl

/-- The extraction from an arbitrary family recovers the maps on all inputs. -/
theorem recover (g : S.Edges) : S.changeBy (S.lifts.symm g) = S.forget g := by
  rw [← S.forget_lifts,Equiv.apply_symm_apply]

/-- The correction acts by actual translation at the target. -/
theorem change_apply (h : (P.tensor (Kernel π)).Values) (e : Edge V)
    (a : B ⊗[k] P.A e.1) :
    (S.changeBy h e).val a = insert π (P.A e.2.1) (h e) + (S.family e).val a :=
  move_apply π (S.lift e) (h e) a

end Source
end Core

end SHIGURE.AffineReduction
