import Formal.SHIGURE.Part4.Ariadne.ParameterBlockSystem
import Formal.SHIGURE.Part4.Ariadne.ParameterBlockPlan

/-! # The local inputs of a primitive affine cover in Theorem 11.11 -/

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

/-- Generate all blocks and sections from ambient coefficients alone. -/
def initial (j : J) : Plan k D (anchor M d) P :=
  prepare M d K D (U j) (O j) fin (rhs M d K c D (U j))

/-- Use those same data with the operations realized at the given point. -/
def plans (j : J) : Plan k D (selection L (ref M d p.val)) P :=
  indexAt L M d p.val K D (initial M d K c D fin U O j)

/-- Theorem 11.11. The evaluation hypothesis for the entire cover
follows from the primitive operations, including at a nonzero point
when the origin is not admissible. -/
theorem plans_eq (j : J) :
    atValue (plans L M d K c D fin U O p j).sys (plans L M d K c D fin U O p j).par p.val =
      Blocks.actual k (scalar L (ref M d p.val)) D (O j) (U j)
        (realize L M d K c D.P p) (realize_laws L M d K c D.P p).2 :=
  matrix_eq L M d K c D (U j) (O j) p

end SHIGURE.Ariadne.AffineFamily
