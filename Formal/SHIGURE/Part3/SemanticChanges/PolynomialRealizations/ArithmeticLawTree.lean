import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticTheoryLaw

/-! # Named equational derivations for the scalar Laws of Definition 6.1

A tree fixes the names of its hypotheses before restricting the presentation.
Checking the tree in the surviving signature uses no choice of alternative leaves.
All intermediate terms come from retained equations by the indicated operations.
-/

universe u
namespace SHIGURE.PolynomialRealizations

open RealizationFamilies

/-- A finite inference tree. Even coincident hypotheses retain their own names. -/
inductive LawTree (k N : Type u) where
  | leaf (name : N)
  | symm (p : LawTree k N)
  | trans (p q : LawTree k N)
  | add (p q : LawTree k N)
  | scale (c : k) (p : LawTree k N)

namespace LawTree

variable {k N : Type u} {sig : Signature.{u}}

/-- The names read by a fixed derivation, independently of any interpretation of the leaves. -/
def uses : LawTree k N → Set N
  | .leaf a => {a}
  | .symm p | .scale _ p => uses p
  | .trans p q | .add p q => uses p ∪ uses q

/-- Type checking a derivation in a signature with a given table of named equations. -/
inductive Checks (entry : N → ArithmeticEquation k sig → Prop) :
    LawTree k N → ArithmeticEquation k sig → Prop where
  | leaf {a e} (h : entry a e) : Checks entry (.leaf a) e
  | symm {p Γ s} {x y : PolynomialTerm k sig Γ s}
      (h : Checks entry p ⟨Γ, s, x, y⟩) : Checks entry (.symm p) ⟨Γ, s, y, x⟩
  | trans {p q Γ s} {x y z : PolynomialTerm k sig Γ s}
      (h : Checks entry p ⟨Γ, s, x, y⟩) (g : Checks entry q ⟨Γ, s, y, z⟩) :
      Checks entry (.trans p q) ⟨Γ, s, x, z⟩
  | add {p q Γ s} {x y z w : PolynomialTerm k sig Γ s}
      (h : Checks entry p ⟨Γ, s, x, y⟩) (g : Checks entry q ⟨Γ, s, z, w⟩) :
      Checks entry (.add p q) ⟨Γ, s, .add x z, .add y w⟩
  | scale {p Γ s} {x y : PolynomialTerm k sig Γ s} (c : k)
      (h : Checks entry p ⟨Γ, s, x, y⟩) :
      Checks entry (.scale c p) ⟨Γ, s, .smul c x, .smul c y⟩

/-- Only the named leaves of this tree need to hold, on any test carrier. -/
theorem Checks.sound {entry : N → ArithmeticEquation k sig → Prop}
    {p : LawTree k N} {e : ArithmeticEquation k sig} (h : Checks entry p e)
    {A : Structure sig} (M : CarrierArithmetic k A)
    (valid : ∀ a ∈ p.uses, ∀ l, entry a l → M.Satisfies l.2.2) : M.Satisfies e.2.2 := by
  induction h with
  | leaf h => exact valid _ (Set.mem_singleton _) _ h
  | symm _ ih => exact fun x => (ih valid x).symm
  | trans _ _ ih ig =>
    exact fun x => (ih (fun a ha => valid a (.inl ha)) x).trans
      (ig (fun a ha => valid a (.inr ha)) x)
  | add _ _ ih ig =>
    intro x
    simp only [CarrierArithmetic.value]
    exact congrArg₂ (M.add _) (ih (fun a ha => valid a (.inl ha)) x)
      (ig (fun a ha => valid a (.inr ha)) x)
  | scale c _ ih =>
    intro x
    simp only [CarrierArithmetic.value]
    exact congrArg (M.scale _ c) (ih valid x)

end LawTree
end SHIGURE.PolynomialRealizations
