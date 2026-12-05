import Formal.SHIGURE.Part3.SemanticChanges.CompletionExamples.AffineProtocolModels
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! # Native affine protocol maps and the first positive/negative tests

## Implementation notes

A candidate is an arbitrary coefficient sequence satisfying the written
difference equations. It constructs an ordinary Part I structure map and
then a FixedModel arrow. Conversely the equation is extracted from the
actual d_n preservation square; it is not a field of the semantic map.
-/

universe u

namespace SHIGURE.SemanticChanges.AffineProtocol

open CategoryTheory

variable {R : Type u} [CommRing R] {a b : ℕ → R}

/-- The original difference equations classify translations between two protocols. -/
def IsSolution (a b c : ℕ → R) : Prop :=
  ∀ n, c n - 2 * c (n + 1) = b n - a n

/-- The whole sequence is retained alongside its original equations. -/
abbrev Solutions (a b : ℕ → R) := {c : ℕ → R // IsSolution a b c}

/-- The zero sequence is a solution between every protocol and itself. -/
theorem zero_solution (a : ℕ → R) : IsSolution a a (fun _ => 0) := by
  intro n
  simp only [mul_zero, sub_self]

/-- The state components translate by c; both shared sorts keep identity maps. -/
def carrierMaps (c : ℕ → R) : ∀ s, carrier R s → carrier R s
  | .state n, x => x + c n
  | .parameter, p => p
  | .observation, o => o

/-- The written difference equation gives the actual d_n square at every input. -/
theorem down_square (c : Solutions a b) (n : ℕ) (x : R) :
    (2 * x + a n) + c.val n = 2 * (x + c.val (n + 1)) + b n := by
  have h := c.property n
  dsimp only [IsSolution] at h
  linear_combination h

/-- Every full solution produces an actual structure-preserving arrow. -/
def modelMap (c : Solutions a b) : model R a ⟶ model R b :=
  ObjectProperty.homMk {
    onSort := carrierMaps c.val
    total_comm := fun op xs => by
      cases op with
      | zero => rfl
      | add => rfl
      | translate n =>
        let x : R := xs .here
        let p : R := xs (.there .here)
        change ((x + p) + c.val n : R) = (x + c.val n) + p
        ring
      | down n => exact down_square c n (xs .here)
      | read n => rfl
    relation_mem := fun e => nomatch e
    partial_mem := fun e => nomatch e
    partial_comm := fun e => nomatch e
    quantity_comm := fun e => nomatch e }

/-- Every solution is a native semantic arrow fixing the parameter and observation reduct. -/
def fixedMap (c : Solutions a b) : fixedModel R a ⟶ fixedModel R b :=
  FixedModel.Hom.mk (modelMap c) (fun s x => by cases s <;> rfl)

/-- The native map reads the entire original solution sequence without reindexing. -/
theorem fixedMap_state (c : Solutions a b) (n : ℕ) (x : R) :
    (FixedModel.Hom.modelHom (fixedMap c)).hom.onSort (.state n) x = x + c.val n := rfl

/-- The zero solution gives the actual identity arrow on the whole fixed model. -/
theorem fixedMap_zero (a : ℕ → R) : fixedMap (⟨fun _ => 0, zero_solution a⟩ : Solutions a a) =
    𝟙 (fixedModel R a) := by
  apply FixedModel.Hom.ext
  apply Model.hom_ext
  intro s x
  cases s with
  | state n =>
    let y : R := x
    change (y + 0 : R) = y
    exact add_zero y
  | parameter => rfl
  | observation => rfl

/-- Every actual semantic map fixes the shared parameter on every input. -/
theorem parameter_fixed (f : fixedModel R a ⟶ fixedModel R b) (p : R) :
    (FixedModel.Hom.modelHom f).hom.onSort .parameter p = p :=
  FixedModel.Hom.fixes f FixedSort.parameter p

/-- A typed readout of an actual native state component, exposing its scalar codomain. -/
def stateValue (f : fixedModel R a ⟶ fixedModel R b) (n : ℕ) (x : R) : R :=
  (FixedModel.Hom.modelHom f).hom.onSort (.state n) x

/-- Translation preservation forces every actual state map to be an affine translation. -/
theorem state_normalForm (f : fixedModel R a ⟶ fixedModel R b) (n : ℕ) (x : R) :
    stateValue f n x = x + stateValue f n 0 := by
  have h := (FixedModel.Hom.modelHom f).hom.total_comm (.translate n)
    (Assignment.cons (0 : R) (Assignment.cons x Assignment.empty))
  let p : R := (FixedModel.Hom.modelHom f).hom.onSort .parameter x
  have hp : p = x := parameter_fixed f x
  change stateValue f n (0 + x) = stateValue f n 0 + p at h
  rw [zero_add, hp] at h
  exact h.trans (add_comm _ _)

/-- The zero-input d_n square recovers all the original difference equations. -/
theorem extracted_solution (f : fixedModel R a ⟶ fixedModel R b) :
    IsSolution a b (fun n => stateValue f n 0) := by
  intro n
  have h := (FixedModel.Hom.modelHom f).hom.total_comm (.down n) (Assignment.cons (0 : R) Assignment.empty)
  change stateValue f n (2 * 0 + a n) = (2 * stateValue f (n + 1) 0 + b n : R) at h
  rw [mul_zero, zero_add, state_normalForm f n (a n)] at h
  linear_combination h

/-- Identical protocols have the native identity as a positive solution witness. -/
def integerIdentity : fixedModel ℤ (fun _ => 0) ⟶ fixedModel ℤ (fun _ => 0) :=
  fixedMap ⟨fun _ => 0, zero_solution _⟩

/-- The zero sequence is not a solution from a=0 to b=1 over the integers. -/
theorem integer_zero_not_solution :
    ¬ IsSolution (fun _ => (0 : ℤ)) (fun _ => 1) (fun _ => 0) := by
  intro h
  have bad := h 0
  norm_num at bad

/-- No native arrow with all zero-input images zero can join those unequal protocols. -/
theorem integer_no_zero_translation :
    ¬ ∃ f : fixedModel ℤ (fun _ => 0) ⟶ fixedModel ℤ (fun _ => 1),
      ∀ n, stateValue f n 0 = 0 := by
  rintro ⟨f, zero⟩
  apply integer_zero_not_solution
  simpa only [zero] using extracted_solution f

end SHIGURE.SemanticChanges.AffineProtocol
