import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionFinite
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryAlong

/-! # Record families on local solutions of Theorem 13.3

## Implementation notes

The set of keys is fixed at each stage while the answer depends on
the actual local solution. Recording just a preferred answer per stage
would discard other compatible choices before the existence argument.
Membership proofs keep the observed domains explicit.
-/

noncomputable section
namespace SHIGURE.Solutions
universe u v w t r z
open CategoryTheory Opposite Queries
variable {I : Type w} [Category.{z} I] {F : Iᵒᵖ ⥤ Type t}

variable {K : Type u} {E : K → Type v} {S : I → Set K}

/-- The keys observed at each stage and the replies read from each local solution.
Restriction only compares keys that were actually asked. -/
structure Records (F : Iᵒᵖ ⥤ Type t) (E : K → Type v) (S : I → Set K) where
  /-- Questions are retained as the fragment grows. -/
  inc {i j : I} : (i ⟶ j) → S i ⊆ S j
  /-- Read one sheet from a given solution. -/
  data (i : I) : F.obj (op i) → Sheet E (S i)
  /-- Reading commutes with restriction of the solution. -/
  cut {i j : I} (a : i ⟶ j) (x : F.obj (op j)) (k : K) (p : k ∈ S i) :
    data i (F.map a.op x) k p = data j x k (inc a p)

variable (r : Records F E S) (x : F.sections)

/-- The responses belonging to the selected section. -/
def Records.sheet (i : I) := r.data i (x.val (op i))

/-- Each response is stable along a transition of that section. -/
theorem Records.stable (i j : I) (a : i ⟶ j) (k : K) (p : k ∈ S i) :
    r.sheet x i k p = r.sheet x j k (r.inc a p) := by
  have h := r.cut a (x.val (op j)) k p
  rw [x.property] at h
  exact h

/-- Thus any two readings in a directed family agree wherever both exist. -/
theorem Records.agree [IsFiltered I] :
    ∀ i j k (p : k ∈ S i) (q : k ∈ S j), r.sheet x i k p = r.sheet x j k q := by
    intro i j k p q
    let l := IsFiltered.max i j
    exact (r.stable x i l (IsFiltered.leftToMax i j) k p).trans
      (r.stable x j l (IsFiltered.rightToMax i j) k q).symm

end SHIGURE.Solutions
