import Formal.SHIGURE.Part3.SemanticChanges.CompletionExamples.AffineProtocolHomEquivalence
import Mathlib.Algebra.Algebra.Hom

/-! # Arbitrary coefficient maps on the actual affine protocol

Ring homomorphisms act on every original state and shared parameter. Their
commuting square with all native semantic arrows is checked in the original
Part I model category, not only on a selected list of coefficients.
-/

universe u

namespace SHIGURE.SemanticChanges.AffineProtocol

open CategoryTheory

variable {R S U : Type u} [CommRing R] [CommRing S] [CommRing U]

/-- Every ring map acts on the complete original coefficient sequence. -/
def mapSolution (f : R →+* S) {a b : ℕ → R} (c : Solutions a b) :
    Solutions (f ∘ a) (f ∘ b) :=
  ⟨f ∘ c.val, by
    intro n
    have h := congrArg f (c.property n)
    simpa only [map_sub, map_mul, map_ofNat, Function.comp_apply] using h⟩

/-- Coefficient maps retain their exact values at every sequence index. -/
theorem mapSolution_apply (f : R →+* S) {a b : ℕ → R}
    (c : Solutions a b) (n : ℕ) : (mapSolution f c).val n = f (c.val n) := rfl

/-- The scalar coefficient map is an actual arrow of the original model category. -/
def coefficientMap (f : R →+* S) (a : ℕ → R) :
    model R a ⟶ model S (f ∘ a) := ObjectProperty.homMk {
  onSort := fun s => match s with
    | .state _ => f
    | .parameter => f
    | .observation => id
  total_comm := fun op xs => by
    cases op with
    | zero => exact map_zero f
    | add => exact map_add f _ _
    | translate n => exact map_add f _ _
    | down n =>
      let x : R := xs .here
      change f (2 * x + a n) = (2 * f x + f (a n) : S)
      simp only [map_add, map_mul, map_ofNat]
    | read n => rfl
  relation_mem := fun e => nomatch e
  partial_mem := fun e => nomatch e
  partial_comm := fun e => nomatch e
  quantity_comm := fun e => nomatch e }

/-- State coefficient transport is the original ring map, without a flatness condition. -/
theorem coefficientMap_state (f : R →+* S) (a : ℕ → R) (n : ℕ) (x : R) :
    (coefficientMap f a).hom.onSort (.state n) x = f x := rfl

/-- The same ring map acts on the one shared external parameter. -/
theorem coefficientMap_parameter (f : R →+* S) (a : ℕ → R) (x : R) :
    (coefficientMap f a).hom.onSort .parameter x = f x := rfl

/-- Identity coefficient transport recovers the entire original model map. -/
theorem coefficientMap_id (a : ℕ → R) : coefficientMap (RingHom.id R) a = 𝟙 (model R a) := by
  apply Model.hom_ext
  intro s x
  cases s <;> rfl

/-- Successive coefficient transports compose on all original carriers. -/
theorem coefficientMap_comp (f : R →+* S) (g : S →+* U) (a : ℕ → R) :
    coefficientMap f a ≫ coefficientMap g (f ∘ a) = coefficientMap (g.comp f) a := by
  apply Model.hom_ext
  intro s x
  cases s <;> rfl

/-- The identity ring map keeps every solution sequence, not just its equations. -/
theorem mapSolution_id {a b : ℕ → R} (c : Solutions a b) : mapSolution (RingHom.id R) c = c := by
  apply Subtype.ext
  rfl

/-- Every two-step coefficient change retains the composite ring map on the whole solution. -/
theorem mapSolution_comp (f : R →+* S) (g : S →+* U) {a b : ℕ → R}
    (c : Solutions a b) : mapSolution g (mapSolution f c) = mapSolution (g.comp f) c := by
  apply Subtype.ext
  rfl

/-- Coefficient transport commutes with the entire native semantic arrow reconstructed from any solution. -/
theorem coefficient_square (f : R →+* S) {a b : ℕ → R} (c : Solutions a b) :
    modelMap c ≫ coefficientMap f b = coefficientMap f a ≫ modelMap (mapSolution f c) := by
  apply Model.hom_ext
  intro s x
  cases s with
  | state n =>
    let y : R := x
    change f (y + c.val n) = (f y + f (c.val n) : S)
    exact map_add f _ _
  | parameter => rfl
  | observation => rfl

/-- An arbitrary original native arrow has the same coefficient square after all of its values are recovered. -/
theorem coefficient_square_all (f : R →+* S) {a b : ℕ → R}
    (h : fixedModel R a ⟶ fixedModel R b) :
    FixedModel.Hom.modelHom h ≫ coefficientMap f b =
      coefficientMap f a ≫ modelMap (mapSolution f (protocolHomEquiv h)) := by
  have recovered := congrArg (fun k => FixedModel.Hom.modelHom k)
    (protocolHomEquiv.symm_apply_apply h)
  change modelMap (protocolHomEquiv h) = FixedModel.Hom.modelHom h at recovered
  rw [← recovered]
  exact coefficient_square f (protocolHomEquiv h)

end SHIGURE.SemanticChanges.AffineProtocol
