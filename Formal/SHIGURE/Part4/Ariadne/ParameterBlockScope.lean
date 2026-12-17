import Formal.SHIGURE.Part4.Ariadne.ParameterBlockRecover
import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverScope

/-! # Enlarging permissions in a primitive affine family in Theorem 11.11 -/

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
  {S T : Set D.Candidate}

/-- Every permission enlargement commutes with affine restoration. -/
theorem restore_widen (h : S ⊆ T) :
    restoreRepair L M d K c D fin U O p outside cover S ⋙
      repairInclusion D (realize L M d K c D.P p) h =
    widen (plans L M d K c D fin U O p) p.val h ⋙
      restoreRepair L M d K c D fin U O p outside cover T :=
  decode_widen (plans L M d K c D fin U O p) p.val (scalar L (ref M d p.val))
    (realize_laws L M d K c D.P p).2 (plans_eq L M d K c D fin U O p) outside cover h

/-- Encoding a repair commutes with the same inclusion. -/
theorem store_widen (h : S ⊆ T) :
    storeRepair L M d K c D fin U O p outside S ⋙
      widen (plans L M d K c D fin U O p) p.val h =
    repairInclusion D (realize L M d K c D.P p) h ⋙
      storeRepair L M d K c D fin U O p outside T :=
  encode_widen (plans L M d K c D fin U O p) p.val (scalar L (ref M d p.val))
    (realize_laws L M d K c D.P p).2 (plans_eq L M d K c D fin U O p) outside h

end SHIGURE.Ariadne.AffineFamily
