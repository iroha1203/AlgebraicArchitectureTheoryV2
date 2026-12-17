import Formal.SHIGURE.Part4.DeformationsObstructions.ThickFixed

/-! # Completing the prescribed lifts on a closed part (Section 12.4) -/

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

variable (U : Closed K) (f : P.Family R)
  (c : (P.extend B).C2 K) (a : P.Prescribed π K U f)
  (hp : Function.Surjective π) (h : P.Law K R (P.lower π K c) f)

include hp h in
/-- Lift the unconstrained edges using surjectivity and keep the prescribed
lifts on the fixed part, without requesting any face equation elsewhere. -/
theorem reference :
    ∃ S : P.Source π K c, S.original = f ∧ ∀ i : U.edges, S.family i.val = (a i).val := by
  classical
  let lift (e : Edge V) : Fiber π (P.ρ e) (f e) :=
    if he : e ∈ U.edges then a ⟨e,he⟩ else
      Classical.indefiniteDescription _ (exists_operation π (P.ρ e) hp (f e))
  refine ⟨⟨f,h,lift⟩,rfl,fun i => ?_⟩
  change (lift i.val).val = _
  simp only [lift,dif_pos i.property]

variable [∀ x, Module.Free k (P.A x)]

/-- The defect of any such extension vanishes on every fixed face. -/
theorem relative (ha : P.FixedLaw π K U f c a) (S : P.Source π K c)
    (e : ∀ i : U.edges, S.family i.val = (a i).val) (i : K.F) (hi : i ∈ U.faces) :
    S.defect i = 0 := by
  apply faithful π (P.A (K.tgt i))
  rw [S.defect_apply,map_zero,residual_apply,
    P.word_inside π K U f a _ e _ (U.face i hi).2.2.1,
    P.word_inside π K U f a _ e _ (U.face i hi).2.2.2]
  exact sub_eq_zero.mpr (ha i hi 0)

end Core

end SHIGURE.AffineReduction
