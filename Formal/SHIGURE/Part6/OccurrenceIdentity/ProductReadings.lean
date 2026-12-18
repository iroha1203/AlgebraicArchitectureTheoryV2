import Mathlib.Data.Setoid.Basic
import Formal.SHIGURE.Part6.OccurrenceIdentity.ContextEquivalence

/-! # Initial readings and auxiliary attributes (Setting 17.9)

## Implementation notes

The joint kernel is a setoid on the original occurrences. Keeping the first
component in the product makes its preservation automatic in both problems.
Soundness uses the full vocabulary of Definition 17.4, including any specified
quotient evaluators. The evaluation-only problem does not imply functionality.
-/

namespace SHIGURE.Occurrence

universe u v w

/-- Joint reading of Setting 17.9 on one sort. -/
def joint {X : Type u} {W : Type v} {U : Type w} (p : X → W) (a : X → U) : Setoid X :=
  Setoid.ker fun x => (p x, a x)

/-- A collision requires equality of both the initial reading and the attribute. -/
theorem joint_iff {X : Type u} {W : Type v} {U : Type w} (p : X → W) (a : X → U) (x y) :
    (joint p a).r x y ↔ p x = p y ∧ a x = a y := ⟨Prod.mk.inj, fun h => Prod.ext h.1 h.2⟩

variable {σ : Signature.{u}} {E : σ.SortType → Type u}
  {W : σ.SortType → Type v} {U : σ.SortType → Type w}

/-- The family of kernels in the simultaneous identification problem. -/
def products (p : ∀ s, E s → W s) (a : ∀ s, E s → U s) (s) : Setoid (E s) :=
  joint (p s) (a s)

/-- Access either component of the joint kernel in a specified sort. -/
theorem products_iff (p : ∀ s, E s → W s) (a : ∀ s, E s → U s) (s) (x y : E s) :
    (products p a s).r x y ↔ p s x = p s y ∧ a s x = a s y :=
  joint_iff _ _ _ _

namespace Vocabulary

variable (V : Vocabulary (σ := σ) E) (P : System (σ := σ) E)
  (p : ∀ s, E s → W s) (a : ∀ s, E s → U s)

/-- Setting 17.9, separate evaluations while respecting the original requests. -/
def Separates : Prop := P.Extends (products p a) ∧ products p a ≤ V.agreement

/-- Setting 17.9, retain the initial reading and satisfy all of Definition 17.4. -/
def SoundProduct : Prop := V.Sound P (products p a)

/-- The two conditions in the evaluation-only problem of Setting 17.9. -/
theorem separates_iff :
    V.Separates P p a ↔ P.Extends (products p a) ∧ products p a ≤ V.agreement := Iff.rfl

/-- Test the entire joint kernel against the three conditions of Definition 17.4. -/
theorem soundProduct_iff : V.SoundProduct P p a ↔ V.Sound P (products p a) := Iff.rfl

variable {V P p a}

/-- Theorem 17.11, the actual kernel of every sound product satisfies (17.6). -/
theorem SoundProduct.bounds (h : V.SoundProduct P p a) :
    P.closure ≤ products p a ∧
      products p a ≤ fun s => Setoid.ker (p s) ⊓ V.agreement s := by
  have hs : V.Sound P (products p a) := h
  exact ⟨P.closure_le _ hs.1.1 hs.1.2.1,
    fun s x y hxy => ⟨((joint_iff _ _ _ _).mp hxy).1, (hs.bounds s x y).2 hxy⟩⟩

/-- Every sound product solves the evaluation-only problem. -/
theorem SoundProduct.separates (h : V.SoundProduct P p a) : V.Separates P p a :=
  ⟨h.1.1, fun s _ _ hxy => (h.bounds.2 s hxy).2⟩

end Vocabulary
end SHIGURE.Occurrence
