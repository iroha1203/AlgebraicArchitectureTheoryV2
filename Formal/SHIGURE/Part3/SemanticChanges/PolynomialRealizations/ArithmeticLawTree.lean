import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSupport

/-! # Named equational derivations for the scalar Laws of Definition 6.1

A tree fixes the names of its hypotheses before restricting the presentation.
Checking the tree in the surviving signature uses no choice of alternative leaves.
Reflexivity and substitution also record the primitive names and the ordered
contexts of intermediate terms, even when no Law is used.
-/

universe u
namespace SHIGURE.PolynomialRealizations

open RealizationFamilies DeclarationContext

/-- A finite inference tree. Even coincident hypotheses retain their own names. -/
inductive LawTree (k N : Type u) (P : PrimitivePresentation.{u}) where
  | refl {Γ : List P.signature.SortType} {s} (x : PolynomialTerm k P.signature Γ s)
  | leaf (name : N)
  | symm (p : LawTree k N P)
  | trans (p q : LawTree k N P)
  | add (p q : LawTree k N P)
  | scale (c : k) (p : LawTree k N P)
  | subst (Δ : List P.signature.SortType) (p : LawTree k N P) {n : ℕ} (q : Fin n → LawTree k N P)

namespace LawTree

variable {k N : Type u} {P : PrimitivePresentation.{u}} {U : DeclarationContext P}

/-- The names read by a fixed derivation, independently of any interpretation of the leaves. -/
def uses : LawTree k N P → Set N
  | .refl _ => ∅
  | .subst _ p q => uses p ∪ ⋃ i, uses (q i)
  | .leaf a => {a}
  | .symm p | .scale _ p => uses p
  | .trans p q | .add p q => uses p ∪ uses q

/-- Primitive support contributed by intermediate terms and variable contexts.
A named leaf is checked separately using the equation of the retained name. -/
def primitives : LawTree k N P → Set (Declaration P)
  | .leaf _ => ∅
  | .refl x => ArithmeticSupport.names ⟨_, _, x, x⟩
  | .symm p | .scale _ p => primitives p
  | .trans p q | .add p q => primitives p ∪ primitives q
  | .subst Δ p q => Declaration.sorts Δ ∪ primitives p ∪ ⋃ i, primitives (q i)

/-- The original variable position indexes its proof even when sorts coincide. -/
def slot {S : Type u} {Γ : List S} {s : S} (i : Var Γ s) : Fin Γ.length :=
  ⟨i.position, by
    induction i with
    | here => exact Nat.zero_lt_succ _
    | there _ ih => exact Nat.succ_lt_succ ih⟩

/-- Type checking a derivation in a signature with a given table of named equations. -/
inductive Checks (U : DeclarationContext P) (entry : N → ArithmeticEquation k (Selected.signature U) → Prop) :
    LawTree k N P → ArithmeticEquation k (Selected.signature U) → Prop where
  | refl {Γ s} (x : PolynomialTerm k P.signature Γ s)
      (h : ArithmeticSupport.names ⟨Γ, s, x, x⟩ ⊆ U.declarations) :
      Checks U entry (.refl x) (ArithmeticSupport.select ⟨Γ, s, x, x⟩ h)
  | leaf {a e} (h : entry a e) : Checks U entry (.leaf a) e
  | symm {p Γ s} {x y : PolynomialTerm k (Selected.signature U) Γ s}
      (h : Checks U entry p ⟨Γ, s, x, y⟩) : Checks U entry (.symm p) ⟨Γ, s, y, x⟩
  | trans {p q Γ s} {x y z : PolynomialTerm k (Selected.signature U) Γ s}
      (h : Checks U entry p ⟨Γ, s, x, y⟩) (g : Checks U entry q ⟨Γ, s, y, z⟩) :
      Checks U entry (.trans p q) ⟨Γ, s, x, z⟩
  | add {p q Γ s} {x y z w : PolynomialTerm k (Selected.signature U) Γ s}
      (h : Checks U entry p ⟨Γ, s, x, y⟩) (g : Checks U entry q ⟨Γ, s, z, w⟩) :
      Checks U entry (.add p q) ⟨Γ, s, .add x z, .add y w⟩
  | scale {p Γ s} {x y : PolynomialTerm k (Selected.signature U) Γ s} (c : k)
      (h : Checks U entry p ⟨Γ, s, x, y⟩) :
      Checks U entry (.scale c p) ⟨Γ, s, .smul c x, .smul c y⟩
  | subst {Γ s} {x y : PolynomialTerm k (Selected.signature U) Γ s}
      {p : LawTree k N P} {q : Fin Γ.length → LawTree k N P}
      {Δ : List P.signature.SortType} (hd : Declaration.sorts Δ ⊆ U.declarations)
      (θ φ : ArithmeticSubstitution k (Selected.signature U) Γ (Selected.context Δ hd))
      (hp : Checks U entry p ⟨Γ, s, x, y⟩)
      (hq : ∀ {t} (i : Var Γ t),
        Checks U entry (q (slot i)) ⟨Selected.context Δ hd, t, θ i, φ i⟩) :
      Checks U entry (.subst Δ p q)
        ⟨Selected.context Δ hd, s, substituteArithmetic θ x, substituteArithmetic φ y⟩

/-- Only the named leaves of this tree need to hold, on any test carrier. -/
theorem Checks.sound {entry : N → ArithmeticEquation k (Selected.signature U) → Prop}
    {p : LawTree k N P} {e : ArithmeticEquation k (Selected.signature U)} (h : Checks U entry p e)
    {A : Structure (Selected.signature U)} (M : CarrierArithmetic k A)
    (valid : ∀ a ∈ p.uses, ∀ l, entry a l → M.Satisfies l.2.2) : M.Satisfies e.2.2 := by
  induction h with
  | refl _ _ => exact fun _ => rfl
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
  | @subst Γ s x y p q Δ hd θ φ _ _ ih ig =>
    intro z
    change M.value z (substituteArithmetic θ x) = M.value z (substituteArithmetic φ y)
    rw [M.value_substitute, M.value_substitute]
    refine (ih (fun a ha => valid a (.inl ha)) _).trans ?_
    apply congrArg (fun w => M.value w y)
    apply Assignment.ext
    intro t i
    exact ig i (fun a ha => valid a (.inr (Set.mem_iUnion.mpr ⟨slot i, ha⟩))) z

end LawTree
end SHIGURE.PolynomialRealizations
