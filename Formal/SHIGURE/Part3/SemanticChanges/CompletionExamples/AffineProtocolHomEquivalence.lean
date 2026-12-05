import Formal.SHIGURE.Part3.SemanticChanges.CompletionExamples.AffineProtocolMaps

/-! # All native infinite-protocol arrows and all solution sequences

Example 7.11 classifies the entire Part I fixed-model Hom set. The semantic
input is an arbitrary native arrow, with no affine or linear certificate.
Translation preservation in the preceding file forces its normal form.
-/

universe u

namespace SHIGURE.SemanticChanges.AffineProtocol

open CategoryTheory

variable {R : Type u} [CommRing R] {a b d : ℕ → R}

/-- Evaluation of an identity native arrow is the identity on every state. -/
theorem stateValue_id (a : ℕ → R) (n : ℕ) (x : R) :
    stateValue (𝟙 (fixedModel R a)) n x = x := rfl

/-- The native state readout retains the whole composite map. -/
theorem stateValue_comp (f : fixedModel R a ⟶ fixedModel R b)
    (g : fixedModel R b ⟶ fixedModel R d) (n : ℕ) (x : R) :
    stateValue (f ≫ g) n x = stateValue g n (stateValue f n x) := rfl

/-- The solution construction keeps exactly its original scalar sequence. -/
theorem stateValue_fixedMap (c : Solutions a b) (n : ℕ) (x : R) :
    stateValue (fixedMap c) n x = x + c.val n := rfl

/-- Example 7.11: every native fixed-model arrow corresponds to exactly one full solution. -/
def protocolHomEquiv : (fixedModel R a ⟶ fixedModel R b) ≃ Solutions a b where
  toFun f := ⟨fun n => stateValue f n 0, extracted_solution f⟩
  invFun := fixedMap
  left_inv f := by
    apply FixedModel.Hom.ext
    apply Model.hom_ext
    intro s x
    cases s with
    | state n =>
      let y : R := x
      change (y + stateValue f n 0 : R) = stateValue f n y
      exact (state_normalForm f n y).symm
    | parameter => exact (parameter_fixed f x).symm
    | observation => exact (FixedModel.Hom.fixes f FixedSort.observation x).symm
  right_inv c := by
    apply Subtype.ext
    funext n
    change (0 + c.val n : R) = c.val n
    exact zero_add _

/-- Extracting an arbitrary native arrow reads its actual zero-input image at every stage. -/
theorem protocolHomEquiv_apply (f : fixedModel R a ⟶ fixedModel R b) (n : ℕ) :
    (protocolHomEquiv f).val n = stateValue f n 0 := rfl

/-- The inverse recovers each state value of every original native arrow. -/
theorem protocolHomEquiv_whole_state (f : fixedModel R a ⟶ fixedModel R b)
    (n : ℕ) (x : R) : stateValue f n x = x + (protocolHomEquiv f).val n :=
  state_normalForm f n x

/-- The identity arrow has exactly the zero coefficient sequence. -/
theorem protocolHomEquiv_id (a : ℕ → R) :
    protocolHomEquiv (𝟙 (fixedModel R a)) = ⟨fun _ => 0, zero_solution a⟩ := by
  apply Subtype.ext
  rfl

/-- Adding two full solutions produces the full solution for the composite endpoints. -/
def composeSolutions (c : Solutions a b) (e : Solutions b d) : Solutions a d :=
  ⟨fun n => c.val n + e.val n, by
    intro n
    have hc := c.property n
    have he := e.property n
    linear_combination hc + he⟩

/-- Composition of actual arrows corresponds to componentwise addition of all coefficients. -/
theorem protocolHomEquiv_comp (f : fixedModel R a ⟶ fixedModel R b)
    (g : fixedModel R b ⟶ fixedModel R d) :
    protocolHomEquiv (f ≫ g) = composeSolutions (protocolHomEquiv f) (protocolHomEquiv g) := by
  apply Subtype.ext
  funext n
  change stateValue (f ≫ g) n 0 = stateValue f n 0 + stateValue g n 0
  rw [stateValue_comp, state_normalForm]

/-- Reconstructed solution arrows compose as the existing native category does. -/
theorem fixedMap_comp (c : Solutions a b) (e : Solutions b d) :
    fixedMap c ≫ fixedMap e = fixedMap (composeSolutions c e) := by
  apply FixedModel.Hom.ext
  apply Model.hom_ext
  intro s x
  cases s with
  | state n =>
    let y : R := x
    change ((y + c.val n) + e.val n : R) = y + (c.val n + e.val n)
    exact add_assoc _ _ _
  | parameter => rfl
  | observation => rfl

/-- The special source A^0 gives precisely the equation c_n-2c_(n+1)=a_n. -/
theorem zero_source_solution_iff (a c : ℕ → R) :
    IsSolution (fun _ => 0) a c ↔ ∀ n, c n - 2 * c (n + 1) = a n := by
  simp only [IsSolution, sub_zero]

end SHIGURE.SemanticChanges.AffineProtocol
