import Formal.SHIGURE.Part4.Ariadne.AffineRealRecovery
import Formal.SHIGURE.Part4.Ariadne.ParameterBlockInverse

/-! # Evaluation of the symbolic family in Theorem 11.13

## Implementation notes

The strict inverse laws of Theorem 11.11 give an equivalence of object
types before reading the table. Passing to isomorphism classes here
would lose distinct rows related by vertex translations.
-/

noncomputable section
namespace SHIGURE.Ariadne.AffineFamily
open AffineTower Symbolic CategoryTheory
universe u v w t i r s l
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
  {P : Type i} [AddCommGroup P] [Module k P]
  {V : Type w} [Quiver.{t} V] (L : Edge V → (A ≃ᵃ[k] A))
  (M : Edge V → (A ≃ₗ[k] A)) (d : Edge V → (P →ᵃ[k] A))
  (K : Cells.{w,t,r,s} V) (c : K.F → (P →ᵃ[k] A))
  (D : Layout K) [FiniteDimensional k A] (fin : K.IsFinite)
  {J : Type l} (U : J → Closed K) (O : J → Set (Edge V))
  (p : locus M d K c D.P)
  (outside : ∀ i j, j ≠ i → (U j).edges ⊆ O i)
  (cover : Closed.Covers U)
  (S : Set D.Candidate)

/-- Theorems 11.11 and 11.13. With shared edges retained on the closed
cover, specializing the prepared plans gives exactly the passing rows
of the primitive tables at any admissible value and permission set. -/
def familyRows :
    Family (plans L M d K c D fin U O p) p.val S ≃
      Rows (table ∘ ref M d p.val) K (compareAt p.val K c) D S :=
  Equiv.trans {
    toFun := (restoreRepair L M d K c D fin U O p outside cover S).obj
    invFun := (storeRepair L M d K c D fin U O p outside S).obj
    left_inv := CategoryTheory.Functor.congr_obj (restore_store L M d K c D fin U O p outside cover S)
    right_inv := CategoryTheory.Functor.congr_obj (store_restore L M d K c D fin U O p outside cover S) }
    (repairRows L (ref M d p.val) K (compareAt p.val K c)
      ((align_iff M d p.val K).mpr (aligned M d K c D.P p)) D S)

/-- Theorem 11.13 API for `familyRows`. Two evaluations at zero
recover the global correction at every edge of the cover. -/
theorem familyRows_value (a : Family (plans L M d K c D fin U O p) p.val S) (e : Edge V) :
    (familyRows L M d K c D fin U O p outside cover S a).val e =
      (show A ≃ᵃ[k] A from ((restoreRepair L M d K c D fin U O p outside cover S).obj a).op e) 0 -
        ref M d p.val e 0 :=
  row_value L (ref M d p.val) K (compareAt p.val K c)
    ((align_iff M d p.val K).mpr (aligned M d K c D.P p)) D S
    ((restoreRepair L M d K c D fin U O p outside cover S).obj a) e

/-- Theorem 11.13, equation (11.11). The specialized row recovers
the operation of Theorem 11.11 on every input of the original space. -/
theorem familyRows_operation (a : Family (plans L M d K c D fin U O p) p.val S)
    (e : Edge V) (x : A) :
    (show A ≃ᵃ[k] A from ((restoreRepair L M d K c D fin U O p outside cover S).obj a).op e) x =
      M e x + d e p.val + (familyRows L M d K c D fin U O p outside cover S a).val e := by
  have h := repair_apply L (ref M d p.val) K (compareAt p.val K c)
    ((align_iff M d p.val K).mpr (aligned M d K c D.P p))
    ((restoreRepair L M d K c D fin U O p outside cover S).obj a) e x
  rw [← evaluate (ref M d p.val e) x, ref_apply] at h
  exact h

end SHIGURE.Ariadne.AffineFamily
