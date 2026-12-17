import Formal.SHIGURE.Part4.DeformationsObstructions.ConeInsert
import Mathlib.Data.Set.Finite.Lemmas

/-! # The simplex on all indices containing one cell -/

noncomputable section
namespace SHIGURE.Cech.Cone
open CategoryTheory Opposite
universe u v w t r
variable {I : Type u} [LinearOrder I] {n : ℕ} {i : I}

/-- Every vertex is available at the chosen cell. -/
def Supported (S : Set I) (s : Simplex I n) : Prop := ∀ k, s k ∈ S

variable {S : Set I}

/-- Dropping any vertex preserves support. -/
theorem Supported.face {s : Simplex I (n+1)} (h : Supported S s) (k : Fin (n+2)) :
    Supported S (Cech.face s k) := fun j => h (k.succAbove j)

/-- Adjoining an available smaller vertex stays in the simplex on S. -/
theorem Supported.extend {s : Simplex I n} (h : Supported S s) (hi : i ∈ S)
    (e : i < s 0) : Supported S (prepend s e) := by
  intro k
  cases k using Fin.cases with
  | zero => exact hi
  | succ k => exact h k

/-- A cell belongs to a least cover member. -/
theorem least [Finite I] (h : S.Nonempty) : ∃ i, IsLeast S i := by
  obtain ⟨i,hi,e⟩ := Set.exists_min_image S id (Set.toFinite S) h
  exact ⟨i,hi,fun _ ha => e _ ha⟩

/-- The least vertex can be inserted unless it is already first. -/
theorem cases_first (hi : IsLeast S i) {s : Simplex I n} (hs : Supported S s) :
    i < s 0 ∨ i = s 0 := (hi.2 (hs 0)).lt_or_eq

end SHIGURE.Cech.Cone
