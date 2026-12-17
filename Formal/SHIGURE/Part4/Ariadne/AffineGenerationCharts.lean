import Formal.SHIGURE.Part4.Ariadne.AffineRealRecovery
import Formal.SHIGURE.Part4.Ariadne.UnifyValues

/-! # Equation (11.8) on actual affine tables in Theorem 11.13 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))
variable (T : Edge V → A → A)
variable (K : Cells.{w,t,r,s} V) (c : K.F → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)
  (D : Layout K) (S : Set D.Candidate)

open Assembly
universe l
variable {J : Type l}
variable (C : J → Chart k D (frame L R K c align))
  (out : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (hc : Closed.Covers (fun i => (C i).U))

/-- The primitive table equations and the local data of (11.9),
including all independent internal coordinates, have the same solutions. -/
def chartRows : Glue C S ≃ Rows (table ∘ R) K c D S where
  toFun a := repairRows L R K c align D S ((Unify.recover C out hc S).obj a)
  invFun b := (Unify.coordinates C out S).obj ((repairRows L R K c align D S).symm b)
  left_inv a := by
    dsimp only
    rw [Equiv.symm_apply_apply]
    exact CategoryTheory.Functor.congr_obj (Unify.recover_coordinates C out hc S) a
  right_inv b := by
    dsimp only
    rw [← CategoryTheory.Functor.comp_obj, Unify.coordinates_recover]
    exact Equiv.apply_symm_apply _ _

/-- Evaluating the operation generated on any one patch recovers
the primitive affine output plus exactly the named correction. -/
theorem chart_operation (a : Glue C S) (i : J) (e : (C i).U.edges) (x : A) :
    (show A ≃ᵃ[k] A from ((C i).get.obj (a.point i)).op e.val) x =
      R e.val x + (chartRows L R K c align D S C out hc a).val e.val := by
  rw [← Unify.recover_operation C out hc a i e, repair_apply L R K c align, ← evaluate]
  rfl

/-- Every arrow in generated coordinates is a unique family of
vertex translations solving the original equation in the tables. -/
def chartMoves (a b : Glue C S) :
    (a ⟶ b) ≃ Moves (table ∘ R) K D
      (chartRows L R K c align D S C out hc a).val
      (chartRows L R K c align D S C out hc b).val := by
  let E : Glue C S ≌ Repair (frame L R K c align) D S :=
    CategoryTheory.Equivalence.mk (Unify.recover C out hc S) (Unify.coordinates C out S)
      (eqToIso (Unify.recover_coordinates C out hc S).symm)
      (eqToIso (Unify.coordinates_recover C out hc S))
  exact E.fullyFaithfulFunctor.homEquiv.trans (moveEquiv L R K c align D S _ _)

end SHIGURE.Ariadne.AffineTower
