import Formal.SHIGURE.Part4.Ariadne.ParameterBlockPath

/-! # Fixed relative differentials on every closed piece in Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineFamily
open Quiver AffineTower
universe u v w t i r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
  {P : Type i} [AddCommGroup P] [Module k P]
  {V : Type w} [Quiver.{t} V] {x y z : V} (L : Edge V → (A ≃ᵃ[k] A))
  (M : Edge V → (A ≃ₗ[k] A)) (d : Edge V → (P →ᵃ[k] A)) (v : P)
  {K : Cells.{w,t,r,s} V} (c : K.F → (P →ᵃ[k] A))

variable (D : Layout K) (U : Closed K)

/-- Restricting the ambient vertex action to relative cochains on the
piece gives the same linear map for every parameter. -/
theorem d0_eq :
    Space.d0 k (scalar (fun _ => 1) (ref M d 0)) D.P U =
      Space.d0 k (scalar L (ref M d v)) D.P U := by
  apply LinearMap.ext
  intro b
  apply Subtype.ext
  exact congrArg (fun δ : (anchor M d).C0 →+ (anchor M d).C1 =>
    Piece.localMap δ U.vertices U.edges b.val) (ambient_d0_eq L M d v)

/-- The relative linear part of the local face equation is fixed even
when no parameter satisfies the comparison equations. -/
theorem d1_eq :
    Space.d1 k (scalar (fun _ => 1) (ref M d 0)) D.P U =
      Space.d1 k (scalar L (ref M d v)) D.P U := by
  apply LinearMap.ext
  intro h
  apply Subtype.ext
  exact congrArg (fun δ : (anchor M d).C1 →+ (anchor M d).C2 K =>
    Piece.localMap δ U.edges U.faces h.val) (ambient_d1_eq L M d v K)

end SHIGURE.Ariadne.AffineFamily
