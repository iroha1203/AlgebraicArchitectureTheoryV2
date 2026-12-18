import Formal.SHIGURE.Part4.DeformationsObstructions.MultiDual

/-! # The intrinsic first-order point in Theorem 12.16(4) -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] (S : Generators k A ι)
variable [Fintype ι]
open scoped DualNumber

/-- The dual-number point with coordinates u. -/
def direction (u : Tangent S) : A →ₐ[k] DualNumber k :=
  ((dual_iff S u.val).mpr u.property).choose

/-- The coordinates of a direction are recovered on each generator. -/
theorem direction_apply (u : Tangent S) (i : ι) :
    direction S u (S.val i) = dualAt (center S) u.val i :=
  ((dual_iff S u.val).mpr u.property).choose_spec i

/-- The value on every polynomial, including generators of another presentation. -/
theorem direction_eval (u : Tangent S) (p : MvPolynomial ι k) :
    direction S u (aeval S.val p) = (aeval (center S) p,(terms (center S) p).d u.val) := by
  rw [← dual_eval,← on_generators S _ _ (direction_apply S u),AlgHom.comp_apply]

/-- The constant term is the given point on all elements of A. -/
theorem direction_base (u : Tangent S) (x : A) :
    (direction S u x).fst = algebraMap A k x := by
  obtain ⟨p,rfl⟩ := S.aeval_val_surjective x
  rw [direction_eval,center_eval]
  rfl

/-- Every dual-number point over the given point determines a unique
tangent vector in the chosen presentation. -/
theorem direction_unique (f : A →ₐ[k] DualNumber k) (h : ∀ x, (f x).fst = algebraMap A k x) :
    ∃! u : Tangent S, direction S u = f := by
  let b := fun i => (f (S.val i)).snd
  have e (i : ι) : f (S.val i) = dualAt (center S) b i := by
    change _ = (algebraMap A k (S.val i),_)
    rw [← h]
    rfl
  refine ⟨⟨b,(dual_iff S b).mp ⟨f,e⟩⟩,point_ext S (fun i =>
    (direction_apply S _ i).trans (e i).symm),?_⟩
  intro v hv
  apply Subtype.ext
  funext i
  exact congrArg TrivSqZeroExt.snd ((direction_apply S v i).symm.trans
    (DFunLike.congr_fun hv _))

end SHIGURE.Mixed
