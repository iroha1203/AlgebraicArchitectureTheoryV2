import Formal.SHIGURE.Part6.RepairObservation.Network.Generation
import Formal.SHIGURE.Part6.RepairObservation.Network.Input

/-! # The entire input locus of (21.2) in the tower of Theorem 11.13

## Implementation notes

An arbitrary original operation is allowed because Theorem 11.13 constructs
the necessary core reselections by ratios. For a network given solely by
(21.2), the zero reference operations are one such original family.
Matching linear parts permits actual frames on the ambient space. Checking
the constant terms then selects exactly the common input kernel.
-/

noncomputable section
namespace SHIGURE.Ariadne.Network.Primitives
open Quiver AffineTower
universe u p v w t r s
variable {k : Type u} [Field k] {P : Type p} [AddCommGroup P] [Module k P]
  {A : Type v} [AddCommGroup A] [Module k A]
  {V : Type w} [Quiver.{t} V] {x y : V} {K : Cells.{w,t,r,s} V}
  (D : Primitives k P A K)
  (L : Edge V → A ≃ᵃ[k] A) (U : Closed K)
  (align : ∀ f, linearPart D.M (K.left f) = linearPart D.M (K.right f))
  (fixed : ∀ f ∈ U.faces, D.delta 0 f = 0)
  (pasted : tripleMap D.M K D.c₀ = 0)

/-- Restrict the actual inputs to the entire parameter module of (21.1). -/
abbrev family : InputFamily (D.input U) K (linear k A) (terminal k A)
    (fun _ : V => point k A) where
  op v := selection L (D.ref v.val)
  frame v := D.actual L align v.val

include fixed pasted

/-- Every admissible parameter retains the fixed laws at that parameter. -/
theorem family_fixed (v : D.input U) :
    U.Fixed ((D.family L U align).frame v) :=
  ((D.actual_iff L U align fixed pasted v.val).mp v.property).1

/-- Every point satisfies the actual three-cell comparisons. -/
theorem family_coherent (v : D.input U) :
    ((D.family L U align).frame v).Coherent :=
  ((D.actual_iff L U align fixed pasted v.val).mp v.property).2

/-- A known-information fiber uses all its members and no enumeration.
The family keeps the same operations at the specified ambient parameters. -/
theorem known_fiber {I : Type*} [AddCommGroup I] [Module k I]
    (H : D.input U →ₗ[k] I) (s : I) (v : {v : D.input U // H v = s}) :
    H v.val = s ∧ U.Fixed (D.actual L align v.val.val) ∧
      (D.actual L align v.val.val).Coherent :=
  ⟨v.property, (D.actual_iff L U align fixed pasted _).mp v.val.property⟩

omit fixed pasted

/-- Transport on a native projection kernel is exactly the matrix
from the primitive edge data at every input. -/
theorem edgeRho_label (v : P) (e : Edge V) (b : (selection L (D.ref v)).A e.1) :
    label L (D.ref v) e.2.1 ((selection L (D.ref v)).edgeRho e b) =
      D.M e (label L (D.ref v) e.1 b) := by
  rw [AffineTower.edge]
  exact congrArg (fun g : A ≃ₗ[k] A => g (label L (D.ref v) e.1 b))
    (AffineFamily.ref_linear D.M D.shifts v e)

/-- Equality of the edge matrices suffices for equality of the
transports, even for unrelated reference operations. -/
theorem same_edge (R S : Edge V → A ≃ᵃ[k] A) (e : Edge V)
    (h : (R e).linear = (S e).linear) (b : (selection L R).A e.1) :
    (selection L R).edgeRho e b = (selection L S).edgeRho e b := by
  apply (label L R e.2.1).injective
  rw [AffineTower.edge L R e, h]
  exact (AffineTower.edge L S e b).symm

/-- Common kernel transport for the generated input family, on the
original groups of the tower. -/
theorem same (v : D.input U) (e : Edge V) (b : ((D.family L U align).op 0).A e.1) :
    ((D.family L U align).op v).edgeRho e b =
      ((D.family L U align).op 0).edgeRho e b :=
  same_edge L (D.ref v.val) (D.ref 0) e
    ((AffineFamily.ref_linear D.M D.shifts v.val e).trans
      (AffineFamily.ref_linear D.M D.shifts 0 e).symm) b

/-- The generated edge transports are linear on the native kernels. -/
theorem lin (e : Edge V) (r : k) (b : ((D.family L U align).op 0).A e.1) :
    ((D.family L U align).op 0).edgeRho e (r • b) =
      r • ((D.family L U align).op 0).edgeRho e b :=
  AffineTower.scalar L (D.ref 0) e r b

end SHIGURE.Ariadne.Network.Primitives
