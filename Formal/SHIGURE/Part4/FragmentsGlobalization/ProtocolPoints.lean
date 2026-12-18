import Formal.SHIGURE.Part3.SemanticChanges.CompletionExamples.AffineProtocolNaturalMaps

/-! # Equation (13.4) for the native arrows of Example 13.6

## Implementation notes

Using native fixed-model arrows preserves every operation. Solving a
recurrence only for translations would not prove that the list exhausts
all arrows. The same zero-input extraction over the initial algebra
classifies natural families by the Part III equivalence.
-/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory SemanticChanges.AffineProtocol
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]

/-- All solutions of the inhomogeneous equations over this ring. -/
abbrev Points (a : ℕ → R) := {c : ℕ → R // ∀ n, c n - 2 * c (n+1) = a n}

/-- Use the actual parameter-fixed semantic arrows of Example 7.11.
The only rewriting is removal of the zero source coefficients. -/
def offsets (a : ℕ → R) : Solutions (fun _ => 0) a ≃ Points a :=
  Equiv.subtypeEquivRight (zero_source_solution_iff a)

/-- The correspondence uses preservation of all the original operations. -/
def arrows (a : ℕ → R) :
    (fixedModel R (fun _ => 0) ⟶ fixedModel R a) ≃ Points a :=
  protocolHomEquiv.trans (offsets a)

/-- The recovered translation describes every input of every component. -/
theorem translation {a : ℕ → R} (f : fixedModel R (fun _ => 0) ⟶ fixedModel R a)
    (n : ℕ) (x : R) : stateValue f n x = x + (arrows a f).val n :=
  protocolHomEquiv_whole_state f n x

/-- The same equations classify families natural in all coefficient algebras. -/
def families (a : ℕ → R) : NaturalHom (fun _ => 0) a ≃ Points a :=
  naturalProtocolHomEquiv.trans (offsets a)

/-- A single sequence over the initial algebra determines every component. -/
theorem family_value {a : ℕ → R} (f : NaturalHom (fun _ => 0) a)
    (B : Type u) [CommRing B] [Algebra R B] (n : ℕ) (x : B) :
    stateValue (f.app B) n x = x + algebraMap R B ((families a f).val n) :=
  f.whole_state B n x

/-- Coefficient transport on the specified equations. -/
def changeRing (g : R →+* S) {a : ℕ → R} (c : Points a) : Points (g ∘ a) :=
  ⟨g ∘ c.val, fun n => by
    simpa only [Function.comp_apply,map_sub,map_mul,map_ofNat] using congrArg g (c.property n)⟩

end SHIGURE.Protocol
