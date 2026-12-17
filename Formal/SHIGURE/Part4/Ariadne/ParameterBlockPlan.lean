import Formal.SHIGURE.Part4.Ariadne.ParameterBlockMatrix
import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverPlan
import Formal.SHIGURE.Part4.Ariadne.BlocksFinite

/-! # Local symbolic inputs in Theorem 11.11 -/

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
variable [FiniteDimensional k A] (fin : K.IsFinite)
  (b : P →ᵃ[k] Space.C2 k D.P U (anchor M d))

/-- All coordinates, including the column choice for the private
section, are fixed before the parameter or original operations arrive. -/
def prepare : Symbolic.Plan k D (anchor M d) P where
  U := U
  O := O
  sys := matrix M d K D U O (b 0)
  par := b.linear
  lift := by
    letI := finite (fun _ => 1) (ref M d 0)
    letI := Partition.private_finite k D O U (anchor M d) fin
    exact Blocks.finiteColumns (k := k) (X := Partition.Private k D O U (anchor M d))
      (V := Space.C2 k D.P U (anchor M d)) (matrix M d K D U O (b 0)).D

omit [FiniteDimensional k A] in
/-- Only the selection index changes. All five stored fields are
literally those of the symbolic plan. -/
def indexAt (C : Symbolic.Plan k D (anchor M d) P) :
    Symbolic.Plan k D (selection L (ref M d v)) P :=
  ⟨C.U, C.O, C.sys, C.par, C.lift⟩

omit [FiniteDimensional k A] in
/-- The system used to generate public relations is unchanged. -/
theorem system_eq (C : Symbolic.Plan k D (anchor M d) P) :
    C.sys = (indexAt L M d v K D C).sys := rfl

end SHIGURE.Ariadne.AffineFamily
