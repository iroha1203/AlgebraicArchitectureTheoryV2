import Formal.SHIGURE.Part6.RepairObservation.Restore.Actual
import Formal.SHIGURE.Part6.RepairObservation.Network.GeneratedRepair

/-! # Numerical corrections of the primitive affine network

Proposition 21.9(4) for the network of (21.2).

## Implementation notes

The reference selection in the categorical comparison is built by
ratios. The executable restoration needs only the forward action of
the decoded kernel automorphism. Evaluate it on zero to obtain a
translation vector and add that vector to the actual primitive reply.
No inverse of a reference operation is computed by this algorithm.
-/

namespace SHIGURE.Ariadne.Network.Primitives
open Quiver AffineTower CategoryTheory Freeze Space
universe u p v w t r s
variable {k : Type u} [Field k] {P : Type p} [AddCommGroup P] [Module k P]
  {A : Type v} [AddCommGroup A] [Module k A]
  {V : Type w} [Quiver.{t} V] {K : Cells.{w,t,r,s} V}
  (D : Primitives k P A K)
  (L : Edge V → A ≃ᵃ[k] A) (B : Layout K)
  (align : ∀ f, linearPart D.M (K.left f) = linearPart D.M (K.right f))
  (fixed : ∀ f ∈ B.P.faces, D.delta 0 f = 0)
  (pasted : tripleMap D.M K D.c₀ = 0)
  (S : Set B.Candidate) {l d g : ℕ}
  (a : D.input B.P ≃ₗ[k] (Fin l → k))
  (b : edges B (R := selection L (D.ref 0)) k S ≃ₗ[k] (Fin d → k))
  (c : G2 k B.P (selection L (D.ref 0)) ≃ₗ[k] (Fin g → k))

local notation "𝓕" => D.family L B.P align
local notation "𝓒" => D.coefficient L B.P
local notation "hρ" => D.lin L B.P align
local notation "h₀" => D.family_fixed L B.P align fixed pasted
local notation "hδ" => D.affine L B.P align
local notation "𝓔" => InputFamily.correctionProblem (𝓕) B k hρ 𝓒 h₀ hδ S
local notation "𝓜" => Correction.inCoordinates (𝓔) a b c
local notation "restore" => InputFamily.repairOfCoordinates (𝓕) B k hρ
  (D.same L B.P align) 𝓒 h₀ hδ S a b c

/-- Read all translated amounts directly from the given coordinate
decoder. This can be done before supplying any reference operation. -/
def decodedTranslations (x : Fin d → k) (e : Edge V) : A :=
  let h : Additive (Vertical (linear k A) (point k A)) := (b.symm x).val e
  (show A ≃ᵃ[k] A from h.toMul.val.hom) 0

/-- The amounts coincide with the actual labels of the native tower. -/
theorem decodedTranslations_eq (x : Fin d → k) :
    D.decodedTranslations L B S b x = D.edgeLabels L 0 (b.symm x).val := rfl

variable (v : D.input B.P)

/-- A successful answer of the matrix computation tests the actual
primitive laws on every state in both directions. -/
theorem decoded_laws_iff (x : Fin d → k) :
    (𝓜).Valid (a v) (some x) ↔
      ∀ f y, D.compare v.val f
        (Network.evaluate D.M (D.translations v.val + D.decodedTranslations L B S b x)
          (K.left f) y) =
        Network.evaluate D.M (D.translations v.val + D.decodedTranslations L B S b x)
          (K.right f) y := by
  rw [Correction.valid_some, Correction.equation_inCoordinates_iff,
    D.corrected_iff align, D.decodedTranslations_eq]
  exact D.generated_equation_iff L B align fixed pasted S v (b.symm x)

/-- Proposition 21.9(4). Translation after evaluating the original
edge agrees at every state with the actual repair of Proposition 21.2. -/
theorem repairOfCoordinates_apply (x) (e : Edge V) (y : A) :
    (show A ≃ᵃ[k] A from (restore v x).op e) y =
      D.decodedTranslations L B S b x.val e + D.edge v.val e y :=
  D.realized_edge L B align fixed pasted S v
    ((𝓕).coordinatePoints B k hρ 𝓒 h₀ hδ S a b c v x) e y

end SHIGURE.Ariadne.Network.Primitives
