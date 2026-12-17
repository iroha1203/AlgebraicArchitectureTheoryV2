import Formal.SHIGURE.Part4.Ariadne.ParameterBlockRecover
import Formal.SHIGURE.Part4.Ariadne.ParameterBlockLabel
import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverOperation

/-! # Restoring each primitive affine arrow in Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineFamily
open Quiver AffineTower
universe u v w t i r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
  {P : Type i} [AddCommGroup P] [Module k P]
  {V : Type w} [Quiver.{t} V] {x y z : V} (L : Edge V → (A ≃ᵃ[k] A))
  (M : Edge V → (A ≃ₗ[k] A)) (d : Edge V → (P →ᵃ[k] A)) (v : P)
  (K : Cells.{w,t,r,s} V) (c : K.F → (P →ᵃ[k] A))

open Symbolic CategoryTheory
universe l
variable (D : Layout K) [FiniteDimensional k A] (fin : K.IsFinite)
  {J : Type l} (U : J → Closed K) (O : J → Set (Edge V))
  (p : locus M d K c D.P)
  (outside : ∀ i j, j ≠ i → (U j).edges ⊆ O i)
  (cover : Closed.Covers U)
  {S : Set D.Candidate}

/-- Recover an actual affine operation at any occurrence, on both
public and private edges, directly from the symbolic correction. -/
theorem restore_apply (a : Family (plans L M d K c D fin U O p) p.val S)
    (j : J) (e : (U j).edges) (x : A) :
    (show A ≃ᵃ[k] A from ((restoreRepair L M d K c D fin U O p outside cover S).obj a).op e.val) x =
      M e.val x + d e.val p.val + label L (ref M d p.val) e.val.2.1
        ((correction (plans L M d K c D fin U O p j) p.val (a.point j)).val e) := by
  have h := Symbolic.operation_eq (plans L M d K c D fin U O p) p.val (scalar L (ref M d p.val))
    (realize_laws L M d K c D.P p).2 (plans_eq L M d K c D fin U O p) outside cover a j e
  unfold restoreRepair
  rw [h, base, action]
  exact (add_comm _ (ref M d p.val e.val x)).trans
    (congrArg (· + _) (ref_apply M d p.val e.val x))

/-- Each recovered comparison uses exactly the stored vertex label. -/
theorem restore_vertex {a b : Family (plans L M d K c D fin U O p) p.val S}
    (f : a ⟶ b) (j : J) (x : (U j).vertices) :
    restoredLabel (a := a) (b := b) (plans L M d K c D fin U O p) p.val
      (restoreRepair L M d K c D fin U O p outside cover S) f x.val =
      storedLabel (a := a) (b := b) (plans L M d K c D fin U O p) p.val f j x :=
  restoredLabel_eq (a := a) (b := b) (plans L M d K c D fin U O p) p.val (scalar L (ref M d p.val))
    (realize_laws L M d K c D.P p).2 (plans_eq L M d K c D fin U O p) outside cover f j x

end SHIGURE.Ariadne.AffineFamily
