import Formal.SHIGURE.Part3.SemanticChanges.CompletionExamples.AffineProtocolVocabulary
import Mathlib.Tactic.Ring

/-! # Actual fixed-reduct models for the infinite affine protocol

The three Laws are proved in the existing Part I semantics over every
commutative ring, including the zero ring. The constant observation carrier
is fixed along with the whole parameter structure.
-/

universe u

namespace SHIGURE.SemanticChanges.AffineProtocol

variable (R : Type u) [CommRing R]

/-- Every state and the shared parameter use R; observations have one fixed value. -/
abbrev carrier : SortName.{u} → Type u
  | .state _ => R
  | .parameter => R
  | .observation => PUnit

/-- Interpret the exact primitive formulas T(x,u)=x+u and d(x)=2x+a_n. -/
def realization (a : ℕ → R) : Structure signature.{u} where
  carrier := carrier R
  total
    | .zero, _ => (show R from 0)
    | .add, xs => (show R from (xs .here : R) + (xs (.there .here) : R))
    | .translate _, xs => (show R from (xs .here : R) + (xs (.there .here) : R))
    | .down n, xs => (show R from 2 * (xs .here : R) + a n)
    | .read _, _ => (show PUnit.{u+1} from PUnit.unit)
  relation e := nomatch e
  partialDomain e := nomatch e
  partialValue e := nomatch e
  quantity e := nomatch e

/-- The actual theory retains the empty partial vocabulary, without a new hypothesis. -/
instance theoryNoPartial : IsEmpty (theory.{u}).signature.Partial := ⟨fun e => nomatch e⟩

/-- Every original Law is satisfied by the actual primitive structure. -/
theorem laws (a : ℕ → R) : theory.Holds (realization R a) := by
  intro name
  cases name with
  | zero n =>
    apply (Law.holds_equality_totalValue_iff _ _ _).2
    intro xs
    let x : R := xs .here
    change (x + 0 : R) = x
    exact add_zero x
  | addition n =>
    apply (Law.holds_equality_totalValue_iff _ _ _).2
    intro xs
    let x : R := xs .here
    let p : R := xs (.there .here)
    let q : R := xs (.there (.there .here))
    change (x + (p + q) : R) = (x + q) + p
    ring
  | down n =>
    apply (Law.holds_equality_totalValue_iff _ _ _).2
    intro xs
    let x : R := xs .here
    let p : R := xs (.there .here)
    change (2 * (x + p) + a n : R) = (2 * x + a n) + (p + p)
    ring

/-- The original affine protocol is an actual Part I model with all three Laws. -/
def model (a : ℕ → R) : Model theory.{u} := ⟨realization R a, laws R a⟩

/-- The fixed datum is the native reduct of the zero-coefficient protocol. -/
def fixedData : Structure fixedSignature.{u} :=
  fixedNames.val.restrict (realization R (fun _ => 0))

/-- Changing the coefficient sequence changes no part of the shared fixed structure. -/
theorem fixed_reduct (a : ℕ → R) :
    fixedNames.val.restrict (realization R a) = fixedData R := by
  have domains : (fixedNames.val.restrict (realization R a)).partialDomain =
      (fixedData R).partialDomain := funext fun e => nomatch e
  refine Structure.ext rfl (heq_of_eq ?_) (heq_of_eq (funext fun e => nomatch e))
    (heq_of_eq domains) (Structure.partialValue_heq domains _ _ (fun e => nomatch e))
    (heq_of_eq (funext fun e => nomatch e))
  funext op xs
  cases op <;> rfl

/-- Example 7.11 in the existing category with parameter and observation fixed. -/
def fixedModel (a : ℕ → R) : FixedModel theory.{u} fixedNames (fixedData R) :=
  ⟨model R a, fixed_reduct R a⟩

/-- Read the original translation on a native model's full two-input context. -/
theorem translation_value (a : ℕ → R) (n : ℕ) (x p : R) :
    (fixedModel R a).model.obj.total (.translate n)
      (Assignment.cons x (Assignment.cons p Assignment.empty)) = x + p := rfl

/-- Read the connecting operation at its actual adjacent state sorts. -/
theorem down_value (a : ℕ → R) (n : ℕ) (x : R) :
    (fixedModel R a).model.obj.total (.down n)
      (Assignment.cons x Assignment.empty) = 2 * x + a n := rfl

/-- The native readout takes the same constant value at every state. -/
theorem read_value (a : ℕ → R) (n : ℕ) (x : R) :
    (fixedModel R a).model.obj.total (.read n)
      (Assignment.cons x Assignment.empty) = PUnit.unit := rfl

end SHIGURE.SemanticChanges.AffineProtocol
