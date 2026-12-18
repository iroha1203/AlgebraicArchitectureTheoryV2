import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Axes
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Pivot

/-! # Finding a nonzero entry and normalizing the pivot

## Implementation notes

The scans return the counterexample itself, or a proof that every entry
passed. The same scan finds a bad entry during reduction. Using the actual
finite ranges covers an empty block without a default position.
-/

namespace SHIGURE.Smith

universe u v
variable {R : Type u} [CommRing R] {m n : ℕ}

/-- Test all entries in a given enumeration, retaining a counterexample. -/
def inspectAll {X : Type v} (xs : List X) (cover : ∀ x, x ∈ xs)
    (P : X → Prop) [DecidablePred P] : (∀ x, P x) ⊕' {x // ¬ P x} :=
  match h : xs.find? (fun x => decide (¬ P x)) with
  | none => .inl fun x => by simpa using (List.find?_eq_none.mp h x (cover x))
  | some x => .inr ⟨x, by simpa only [decide_eq_true_eq] using List.find?_some h⟩

/-- Single-axis scan in the pivot step of Lemma 21.24. -/
def scan (P : Fin m → Prop) [DecidablePred P] : (∀ i, P i) ⊕' {i // ¬ P i} :=
  inspectAll (List.finRange m) List.mem_finRange P

/-- Rectangular scan including a potentially empty remaining block. -/
def scanBlock (P : Fin m → Fin n → Prop) [∀ i, DecidablePred (P i)] :
    (∀ i j, P i j) ⊕' {x : Fin m × Fin n // ¬ P x.1 x.2} :=
  match inspectAll ((List.finRange m).product (List.finRange n))
      (fun _ => List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩)
      (fun x => P x.1 x.2) with
  | .inl h => .inl fun i j => h (i, j)
  | .inr x => .inr x

/-- Move a nonzero entry to the leading position and multiply the first row
by a unit. Over the integers this gives the positive pivot of Lemma 21.24. -/
def Arithmetic.start (D : Arithmetic R) (A : Mat R (m+1) (n+1)) (i j) (h : A i j ≠ 0) :
    Result A (fun B => D.normal (B 0 0)) := by
  let B := swapCols (swapRows A 0 i) 0 j
  let f : Transform A B :=
    (Transform.swapRows A 0 i).trans (Transform.swapCols _ 0 j)
  have e : B 0 0 = A i j := by simp only [B, swapCols_left, swapRows_left]
  refine ⟨_, f.trans (Transform.scaleRow B 0 (D.factor (B 0 0))), ?_⟩
  rw [scaleRow_self]
  exact D.normalize _ (by rwa [e])

end SHIGURE.Smith
