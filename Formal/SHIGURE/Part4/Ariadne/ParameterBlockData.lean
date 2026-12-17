import Formal.SHIGURE.Part4.Ariadne.ParameterLawRealize
import Formal.SHIGURE.Part4.Ariadne.BlocksActual

/-! # Fixed coordinates for Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineFamily
open Quiver AffineTower
universe u v w t i r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
  {P : Type i} [AddCommGroup P] [Module k P]
  {V : Type w} [Quiver.{t} V] {x y z : V} (L : Edge V → (A ≃ᵃ[k] A))
  (M : Edge V → (A ≃ₗ[k] A)) (d : Edge V → (P →ᵃ[k] A)) (v : P)
  (K : Cells.{w,t,r,s} V) (c : K.F → (P →ᵃ[k] A))

variable (D : Layout K) (U : Closed K) (O : Set (Edge V))

/-- The origin is used only for ambient coefficients. It is not
assumed to satisfy any comparison or fixed condition. -/
abbrev anchor := selection (fun _ => 1) (ref M d 0)

/-- The partition is unchanged even when the original operations vary. -/
theorem split_eq :
    Partition.split k D O U (anchor M d) =
      Partition.split k D O U (selection L (ref M d v)) := rfl

/-- The value of each transport is fixed in the common kernel. -/
theorem transport_eq (e : Edge V) (a : (anchor M d).A e.1) :
    (anchor M d).edgeRho e a = (selection L (ref M d v)).edgeRho e a := by
  apply (label L (ref M d v) e.2.1).injective
  exact (edge (fun _ => 1) (ref M d 0) e a).trans ((edge L (ref M d v) e a).symm)

/-- The locus may already be empty before imposing the affine equations. -/
theorem empty_of_mismatch (h : ¬ ∀ f, core M (K.left f) = core M (K.right f)) :
    locus M d K c U = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun p hp => h (aligned M d K c U ⟨p,hp⟩)


end SHIGURE.Ariadne.AffineFamily
