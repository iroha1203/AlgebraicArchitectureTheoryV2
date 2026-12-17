import Formal.SHIGURE.Part4.Ariadne.ParameterBlockData

/-! # Fixed path corrections and ambient differentials in Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineFamily
open Quiver AffineTower
universe u v w t i r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
  {P : Type i} [AddCommGroup P] [Module k P]
  {V : Type w} [Quiver.{t} V] {x y z : V} (L : Edge V → (A ≃ᵃ[k] A))
  (M : Edge V → (A ≃ₗ[k] A)) (d : Edge V → (P →ᵃ[k] A)) (v : P)
  (K : Cells.{w,t,r,s} V) (c : K.F → (P →ᵃ[k] A))

/-- Each edge transports the accumulated correction by the same map
at every parameter, so the full path correction is fixed. -/
theorem T_eq (h : (anchor M d).C1) (a : Path x y) :
    (anchor M d).T h a = (selection L (ref M d v)).T h a := by
  induction a with
  | nil => rfl
  | @cons y z a e ih =>
    exact congrArg (fun u : (anchor M d).A z => u + h ⟨y, z, e⟩)
      ((transport_eq L M d v ⟨y, z, e⟩ ((anchor M d).T h a)).trans
        (congrArg ((selection L (ref M d v)).edgeRho ⟨y, z, e⟩) ih))

/-- The full vertex action uses only the fixed edge transports. -/
theorem ambient_d0_eq :
    (anchor M d).d0 = (selection L (ref M d v)).d0 := by
  apply AddMonoidHom.ext
  intro b
  funext e
  exact congrArg (fun u : (anchor M d).A e.2.1 => b e.2.1 - u)
    (transport_eq L M d v e (b e.1))

/-- The face differential is the difference of two fixed path corrections. -/
theorem ambient_d1_eq :
    (anchor M d).d1 K = (selection L (ref M d v)).d1 K := by
  apply AddMonoidHom.ext
  intro h
  funext f
  exact congrArg₂ (fun u w : (anchor M d).A (K.tgt f) => u - w)
    (T_eq L M d v h (K.left f)) (T_eq L M d v h (K.right f))

end SHIGURE.Ariadne.AffineFamily
