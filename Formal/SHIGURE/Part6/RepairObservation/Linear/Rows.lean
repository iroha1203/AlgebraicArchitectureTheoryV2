import Formal.SHIGURE.Part6.LocalVisibilityGluing.RowCriterion
import Formal.SHIGURE.Part6.RepairObservation.Linear.Dual
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # The finite matrix form of Corollary 21.5

## Implementation notes

The known coordinates and the additional probes are stacked without
changing the ambient input. The criterion for the resulting matrix is
Theorem 20.19. The rows may be empty, linearly dependent or repeated.
-/

namespace SHIGURE.Correction

open Matrix Query Query.Decision

variable {k I J N P : Type*} [Field k] [Fintype N]
  (L : Matrix I N k) (Q : Matrix J N k)

/-- Each selected query is the corresponding coordinate of the actual measurement. -/
abbrev scalar (j : J) : Module.Dual k (N → k) :=
  (LinearMap.proj j).comp Q.mulVecLin

/-- The selected matrix computes the product of the individual replies. -/
theorem selected_mulVec (s : Set J) (v : N → k) :
    Q.submatrix (fun j : s => j.val) id *ᵥ v = measurement (scalar Q) s v := rfl

/-- The vertical stack retains precisely the hidden directions. -/
theorem stack_ker :
    (fromRows L Q).mulVecLin.ker = L.mulVecLin.ker ⊓ Q.mulVecLin.ker := by
  ext v
  change fromRows L Q *ᵥ v = 0 ↔ L *ᵥ v = 0 ∧ Q *ᵥ v = 0
  rw [fromRows_mulVec]
  refine ⟨fun h => ⟨funext fun i => congrFun h (.inl i),
    funext fun j => congrFun h (.inr j)⟩, ?_⟩
  rintro ⟨a, b⟩
  rw [a, b]
  funext i
  cases i <;> rfl

omit [Field k] [Fintype N] in
/-- The rows of a stack form the union of the two original row families. -/
theorem stack_rows :
    Set.range (fromRows L Q).row = Set.range L.row ∪ Set.range Q.row := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    cases i with
    | inl i => exact Or.inl ⟨i, rfl⟩
    | inr j => exact Or.inr ⟨j, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr j, rfl⟩

variable [Fintype I] (C : Matrix P N k)

/-- Corollary 21.5 for actual matrices. The right hand side is the sum
of the row space of the known map and the span of just the queried rows. -/
theorem matrix_iff_rows (s : Set J) [Fintype s] :
    L.mulVecLin.ker ⊓ (measurement (scalar Q) s).ker ≤ C.mulVecLin.ker ↔
      Submodule.span k (Set.range C.row) ≤
        Submodule.span k (Set.range L.row) ⊔
          Submodule.span k (Set.range fun j : s => Q.row j.val) := by
  let O := Q.submatrix (fun j : s => j.val) id
  have e : O.mulVecLin = measurement (scalar Q) s :=
    LinearMap.ext (selected_mulVec Q s)
  rw [← e, ← stack_ker, LocalVisibility.ker_le_iff_row_le, stack_rows, Submodule.span_union]
  rfl

end SHIGURE.Correction
