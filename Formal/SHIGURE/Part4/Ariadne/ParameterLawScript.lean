import Formal.SHIGURE.Part4.Ariadne.ParameterLawFixed

/-! # Affine equations for the three-cells of Theorem 11.11

## Implementation notes

The two scripts compare the specified face translations. Using the face
defects here would also insert the drifts of the two paths at each step.
Instead, each suffix acts on the comparison by its fixed linear part.
Accumulating affine maps on the ambient module keeps this calculation
independent of the edge translations and of any admissible point.
-/

noncomputable section
namespace SHIGURE.Ariadne.AffineFamily
open Quiver AffineTower
universe u v w t i r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
  {P : Type i} [AddCommGroup P] [Module k P]
  {V : Type w} [Quiver.{t} V] {x y : V} (L : Edge V → (A ≃ᵃ[k] A))
  (M : Edge V → (A ≃ₗ[k] A)) (d : Edge V → (P →ᵃ[k] A)) (v : P)
  (K : Cells.{w,t,r,s} V) (c : K.F → (P →ᵃ[k] A))
variable {a b : Path x y}

/-- The suffix transports the comparison of a step in Construction 11.2.
Reversing the step negates the resulting affine map. -/
def contribution : Step K.toFaces a b → (P →ᵃ[k] A)
  | .positive f _ p => push (core M p) (c f)
  | .negative f _ p => -push (core M p) (c f)

/-- At any parameter, the two lookups for the suffix in Theorem 11.13
cancel its drift and give the evaluated contribution. -/
theorem contribution_eq_offset (e : Step K.toFaces a b) :
    contribution M K c e v = offset (table ∘ ref M d v) K (compareAt v K c) e := by
  cases e with
  | positive f _ p =>
    change core M p (c f v) = carry (table ∘ ref M d v) p (c f v)
    rw [carry_table, word_linear]
  | negative f _ p =>
    change -core M p (c f v) = -carry (table ∘ ref M d v) p (c f v)
    rw [carry_table, word_linear]

/-- The transported sum of Theorem 11.11 adds the final step on the
left, in the order of composition of the comparison arrows. -/
def comparisonSum : ∀ {b : Path x y}, Script K.toFaces a b → (P →ᵃ[k] A)
  | _, @Path.nil _ .(K.toFaces.steps x y) _ => 0
  | _, @Path.cons _ .(K.toFaces.steps x y) _ _ _ l e =>
    contribution M K c e + comparisonSum l

/-- Evaluation commutes with replay of any script, even before the
face cores have been checked. -/
theorem comparisonSum_eq_replay (l : Script K.toFaces a b) :
    comparisonSum M K c l v = replay (table ∘ ref M d v) K (compareAt v K c) l := by
  induction l with
  | nil => rfl
  | cons l e ih => exact congrArg₂ (· + ·) (contribution_eq_offset M d v K c e) ih

/-- One affine equation per three-cell, with both sums taken at its
common final vertex. -/
def balance (g : K.G) : P →ᵃ[k] A :=
  comparisonSum M K c (K.upper g) - comparisonSum M K c (K.lower g)

/-- Read the two terms of the three-cell equation at an ambient value. -/
theorem balance_apply (g : K.G) :
    balance M K c g v =
      comparisonSum M K c (K.upper g) v - comparisonSum M K c (K.lower g) v := rfl

variable (h : ∀ f, core M (K.left f) = core M (K.right f))

/-- Under the face core equations, the evaluated sum gives the actual
vertical automorphism of the whole script in Theorem 11.11. -/
theorem paste_eq (l : Script K.toFaces a b) :
    (actual L M d v K c h).paste l = upper (shift k (comparisonSum M K c l v)) := by
  apply arrow_injective
  rw [arrow_upper, comparisonSum_eq_replay M d v K c]
  exact replay_table L (ref M d v) K (compareAt v K c) ((align_iff M d v K).mpr h) l

/-- Theorem 11.11. With matching face cores, equality of the actual
pasted comparisons cuts out precisely the common affine zero locus. -/
theorem coherent_iff :
    (actual L M d v K c h).Coherent ↔ ∀ g, balance M K c g v = 0 := by
  refine (coherent_iff_replay L (ref M d v) K (compareAt v K c)
    ((align_iff M d v K).mpr h)).trans ?_
  simp only [balance_apply, sub_eq_zero, comparisonSum_eq_replay M d v K c]

end SHIGURE.Ariadne.AffineFamily
