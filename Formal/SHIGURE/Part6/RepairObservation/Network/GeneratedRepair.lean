import Formal.SHIGURE.Part6.RepairObservation.Network.Spaces
import Formal.SHIGURE.Part6.RepairObservation.Network.Equivalence

/-! # Recovering the repairs of the generated network in Proposition 21.2

## Implementation notes

Apply the general comparison directly to the input kernel obtained from
(21.2). The only hypotheses on primitive data are the face core equations
and the two tests on constant terms. Every correction and reidentification
uses the original kernel. The state module reads their labels exactly.
-/

noncomputable section
namespace SHIGURE.Ariadne.Network.Primitives
open Quiver AffineTower
universe u p v w t r s
variable {k : Type u} [Field k] {P : Type p} [AddCommGroup P] [Module k P]
  {A : Type v} [AddCommGroup A] [Module k A]
  {V : Type w} [Quiver.{t} V] {x y : V} {K : Cells.{w,t,r,s} V}
  (D : Primitives k P A K)
  (L : Edge V → A ≃ᵃ[k] A) (B : Layout K)
  (align : ∀ f, linearPart D.M (K.left f) = linearPart D.M (K.right f))
  (fixed : ∀ f ∈ B.P.faces, D.delta 0 f = 0)
  (pasted : tripleMap D.M K D.c₀ = 0)
  (S : Set B.Candidate) (v : D.input B.P)
open CategoryTheory Freeze

local notation "𝓕" => D.family L B.P align
local notation "𝓒" => D.coefficient L B.P
local notation "hρ" => D.lin L B.P align
local notation "h₀" => D.family_fixed L B.P align fixed pasted
local notation "hδ" => D.affine L B.P align

/-- Equation (21.1) for a generated affine network. -/
abbrev solutions := (𝓕).Solutions B k hρ 𝓒 h₀ hδ S v

local notation "Ω" => D.solutions L B align fixed pasted S v

/-- Proposition 21.2 instantiated without assuming any affine dependence
of the actual defect or constancy of the edge transports. -/
def actualEquivalence : Ω ≌ Repair (D.actual L align v.val) B S :=
  (𝓕).equivalence B k hρ (D.same L B.P align) 𝓒 h₀ hδ S v

/-- Every object of the comparison solves the calculated primitive equation
in the state module with the prescribed face coefficients. -/
theorem solution_value (x : Ω) :
    faceMap D.M K (D.edgeLabels L 0 (EquationAction.value x).val) =
      -D.delta 0 + (-D.defectMap) v.val :=
  (D.generated_equation_iff L B align fixed pasted S v (EquationAction.value x)).mp
    (EquationAction.equation x)

local notation "Ξ" => D.actualEquivalence L B align fixed pasted S v

/-- Realization at each input postcomposes the given affine edge with
the computed translation. This recovers the actual operation on all states. -/
theorem realized_edge (x : Ω) (e : Edge V) (a : A) :
    (show A ≃ᵃ[k] A from ((Ξ).functor.obj x).op e) a =
      D.edgeLabels L 0 (EquationAction.value x).val e + D.edge v.val e a := by
  change (show A ≃ᵃ[k] A from (selection L (D.ref v.val)).base e ≫
    (selection L (D.ref v.val)).act ((EquationAction.value x).val e)) a = _
  rw [AffineTower.base, AffineTower.action, ← D.ref_apply]
  exact congrArg (· + D.ref v.val e a)
    (same_label L (D.ref v.val) (D.ref 0) e.2.1 ((EquationAction.value x).val e))

end SHIGURE.Ariadne.Network.Primitives
