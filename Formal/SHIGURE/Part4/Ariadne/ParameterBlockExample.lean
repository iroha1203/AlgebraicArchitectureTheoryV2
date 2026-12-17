import Formal.SHIGURE.Part4.Ariadne.ParameterBlockData
import Formal.SHIGURE.Part4.Ariadne.ParameterLawLocusExample

/-! # A parameter test on a whole closed presentation in Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineFamily
open Quiver AffineTower
universe u v w t i r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
  {P : Type i} [AddCommGroup P] [Module k P]
  {V : Type w} [Quiver.{t} V] {x y z : V} (L : Edge V → (A ≃ᵃ[k] A))
  (M : Edge V → (A ≃ₗ[k] A)) (d : Edge V → (P →ᵃ[k] A)) (v : P)
  (K : Cells.{w,t,r,s} V) (c : K.F → (P →ᵃ[k] A))

namespace Loops
open CellExample

/-- At the unique allowed value the transport remains exactly that
computed at the excluded origin, for both loops. -/
theorem shifted_transport (k : Type u) [Field k]
    (e : Edge (SingleObj Bool)) (a : (anchor (unit k) (fun _ => (0 : k →ᵃ[k] k))).A e.1) :
    (anchor (unit k) (fun _ => (0 : k →ᵃ[k] k))).edgeRho e a =
      (selection (fun _ => 1) (ref (unit k) (fun _ => 0) (1 : k))).edgeRho e a :=
  transport_eq (fun _ => 1) (unit k) (fun _ => 0) (1 : k) e a

end Loops

end SHIGURE.Ariadne.AffineFamily
