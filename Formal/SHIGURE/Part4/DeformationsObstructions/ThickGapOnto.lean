import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGap

/-! # Every relative class translates any actual affine lift (Section 12.4) -/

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

open CategoryTheory
namespace Source
variable {P π K} {c : (P.extend B).C2 K} (S : P.Source π K c)
variable (L : Layout K) (E : Set L.Candidate)
variable [∀ x, Module.Free k (P.A x)]
variable (e : (P.extend B).Aligned K) (g h l : S.Actual L E)
variable (z : ((P.tensor (Kernel π)).r1 K L E).toAddMonoidHom.ker)

/-- Translation by a closed edge label changes the lift on its very
same edges and preserves all laws. -/
def addCycle (u : (P.extend B).Aligned K) : S.Actual L E := by
  let t := z.val + S.coord L E h
  refine ⟨S.lifts t.val, (S.keeps_iff L E _).mpr t.property,?_⟩
  rw [S.forget_lifts,S.repair_iff u]
  have p : (P.tensor (Kernel π)).r1 K L E z.val = 0 := z.property
  have q : (P.tensor (Kernel π)).d1 K z.val.val = 0 := congrArg Subtype.val p
  change (P.tensor (Kernel π)).d1 K (z.val.val + (S.coord L E h).val) = _
  rw [map_add,q,zero_add]
  exact (S.repair_iff u _).mp (by rw [S.coord_apply]; exact h.property.2)

/-- The resulting difference is exactly the original cocycle. -/
theorem difference_add :
    S.difference L E e (S.addCycle L E h z e) h = z := by
  have p : S.coord L E (S.addCycle L E h z e) = z.val + S.coord L E h :=
    Subtype.ext (S.lifts.symm_apply_apply _)
  apply Subtype.ext
  change S.coord L E (S.addCycle L E h z e) - S.coord L E h = _
  rw [p,add_sub_cancel_right]

/-- Every class is the difference from the given actual object. -/
theorem gap_onto : Function.Surjective (fun g => S.gap L E e g h) := by
  intro y
  obtain ⟨x,rfl⟩ := Cohomology.onto ((P.tensor (Kernel π)).r0 K L E).toAddMonoidHom
    ((P.tensor (Kernel π)).r1 K L E).toAddMonoidHom
    ((P.tensor (Kernel π)).r1_r0 K L E (P.aligned_kernel π K e)) y
  refine ⟨S.addCycle L E h x e,?_⟩
  dsimp only
  rw [gap,S.difference_add]

end Source
end Core

end SHIGURE.AffineReduction
