import Formal.SHIGURE.Part4.Ariadne.AffineGenerationTests
import Formal.SHIGURE.Part4.Ariadne.AffineRealExample

/-! # A test on the empty scope of the affine tower in Theorem 11.13 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower.Sample
open CellExample ReferenceExample
universe u
variable (k : Type u) [Field k] (b : k)

/-- One loop is fixed and the other forbidden, so a solution
must have zero row. The comparison then decides existence. -/
theorem rows_empty :
    Nonempty (Rows (table ∘ loops k) cells (fun _ => b) layout ∅) ↔ b = 0 := by
  rw [← zero_row k b]
  refine ⟨fun ⟨a⟩ => ⟨a, ?_⟩, fun ⟨a,_⟩ => ⟨a⟩⟩
  funext d
  by_cases h : d ∈ layout.candidates
  · exact a.property.2.1 ⟨d,h⟩ (fun h => h)
  · apply a.property.1
    change (d.2.2 : Bool) = false
    exact Bool.eq_false_iff.mpr h

/-- The actual dual family on the two affine loops admits the
empty transversal for zero comparison and rejects it for one. -/
theorem hits_empty :
    ∅ ∈ Transversal.transversals (Transversal.family k layout (selection (loops k) (loops k))
      (scalar (loops k) (loops k))
      (H := frame (loops k) (loops k) cells (fun _ => b) (same k)) (fun _ h => False.elim h)) ↔
      b = 0 :=
  (rows_transversal (loops k) (loops k) cells (fun _ => b) (same k) layout ∅
    (fun _ h => False.elim h) cells_isFinite).symm.trans (rows_empty k b)

end SHIGURE.Ariadne.AffineTower.Sample
