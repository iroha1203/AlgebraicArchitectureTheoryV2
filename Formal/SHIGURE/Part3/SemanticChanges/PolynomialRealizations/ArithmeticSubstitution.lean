import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticEvaluation

/-! # Typed substitution into all Chapter 6 polynomial expressions -/

universe u
namespace SHIGURE.PolynomialRealizations

open RealizationFamilies

variable {k : Type u} {sig : Signature.{u}}
  {Γ Δ Ξ : List sig.SortType} {s : sig.SortType}

/-- A replacement for every typed occurrence in the original context. -/
abbrev ArithmeticSubstitution (k : Type u) (sig : Signature.{u}) (Γ Δ : List sig.SortType) :=
  ∀ {t}, Var Γ t → PolynomialTerm k sig Δ t

/-- Substitute simultaneously in every argument, including quantities and repeated inputs. -/
def substituteArithmetic (θ : ArithmeticSubstitution k sig Γ Δ) :
    ∀ {s}, PolynomialTerm k sig Γ s → PolynomialTerm k sig Δ s
  | _, .var i => θ i
  | _, .total f a => .total f (fun i => substituteArithmetic θ (a i))
  | _, .quantity q a => .quantity q (fun i => substituteArithmetic θ (a i))
  | _, .zero t => .zero t
  | _, .add a b => .add (substituteArithmetic θ a) (substituteArithmetic θ b)
  | _, .smul r a => .smul r (substituteArithmetic θ a)

/-- Proposition 7.9(4) on the actual inputs of any free or locally free model. -/
theorem CarrierArithmetic.value_substitute {A : Structure sig} (M : CarrierArithmetic k A)
    (θ : ArithmeticSubstitution k sig Γ Δ) (x : Assignment A.carrier Δ)
    (p : PolynomialTerm k sig Γ s) :
    M.value x (substituteArithmetic θ p) = M.value ⟨fun i => M.value x (θ i)⟩ p := by
  induction p with
  | var i => rfl
  | zero t => rfl
  | total f a ih =>
    rw [substituteArithmetic, value, value]
    apply congrArg (A.total f)
    apply Assignment.ext
    intro t i
    exact ih ⟨t, i⟩
  | quantity q a ih =>
    rw [substituteArithmetic, value, value]
    apply congrArg (A.quantity q)
    apply Assignment.ext
    intro t i
    exact ih ⟨t, i⟩
  | add a b ia ib => rw [substituteArithmetic, value, ia, ib, value]
  | smul r a ia => rw [substituteArithmetic, value, ia, value]

/-- Substitution of variables in their original order fixes every term. -/
theorem substituteArithmetic_id (p : PolynomialTerm k sig Γ s) :
    substituteArithmetic (fun i => .var i) p = p := by
  induction p with
  | var i => rfl
  | zero t => rfl
  | total f a ih => exact congrArg (PolynomialTerm.total f) (funext ih)
  | quantity q a ih => exact congrArg (PolynomialTerm.quantity q) (funext ih)
  | add a b ia ib => exact congrArg₂ PolynomialTerm.add ia ib
  | smul r a ia => exact congrArg (PolynomialTerm.smul r) ia

/-- Composing replacements agrees with two successive substitutions of the original syntax. -/
theorem substituteArithmetic_comp (θ : ArithmeticSubstitution k sig Γ Δ)
    (φ : ArithmeticSubstitution k sig Δ Ξ) (p : PolynomialTerm k sig Γ s) :
    substituteArithmetic φ (substituteArithmetic θ p) =
      substituteArithmetic (fun i => substituteArithmetic φ (θ i)) p := by
  induction p with
  | var i => rfl
  | zero t => rfl
  | total f a ih => exact congrArg (PolynomialTerm.total f) (funext ih)
  | quantity q a ih => exact congrArg (PolynomialTerm.quantity q) (funext ih)
  | add a b ia ib => exact congrArg₂ PolynomialTerm.add ia ib
  | smul r a ia => exact congrArg (PolynomialTerm.smul r) ia

end SHIGURE.PolynomialRealizations
