import Formal.SHIGURE.Part4.Ariadne.ParameterBlockCover
import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverGlobal

/-! # Global recovery for the affine input of Theorem 11.11 -/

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
  (S : Set D.Candidate)

/-- Record every actual repair and comparison using the prepared coordinates. -/
def storeRepair : Repair (realize L M d K c D.P p) D S ⥤
    Family (plans L M d K c D fin U O p) p.val S :=
  encode (plans L M d K c D fin U O p) p.val (scalar L (ref M d p.val))
    (realize_laws L M d K c D.P p).2 (plans_eq L M d K c D fin U O p) outside S

/-- Restore the operations and reidentifications on all pieces at once. -/
def restoreRepair : Family (plans L M d K c D fin U O p) p.val S ⥤
    Repair (realize L M d K c D.P p) D S :=
  decode (plans L M d K c D fin U O p) p.val (scalar L (ref M d p.val))
    (realize_laws L M d K c D.P p).2 (plans_eq L M d K c D fin U O p) outside cover S

include outside cover in
/-- The primitive affine family has a repair precisely when its
symbolic test has a point at the allowed value. -/
theorem exists_iff : Nonempty (Repair (realize L M d K c D.P p) D S) ↔
    Nonempty (Family (plans L M d K c D fin U O p) p.val S) :=
  Symbolic.repair_iff (plans L M d K c D fin U O p) p.val (scalar L (ref M d p.val))
    (realize_laws L M d K c D.P p).2 (plans_eq L M d K c D fin U O p) outside cover S

end SHIGURE.Ariadne.AffineFamily
