import Formal.SHIGURE.Part4.Ariadne.SubdivisionDemandExample
import Formal.SHIGURE.Part4.Ariadne.TransversalZero
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeFinite

/-! # Nonzero defect with no dual witness after subdivision in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CellExample ReferenceExample Factor
universe o

/-- Subdividing the always allowed second loop preserves a nonzero
defect, but no functional detects it in the quotient. The unique
minimal permission set is empty even for this nonidentity face. -/
theorem split_empty (k : Type o) [Field k] (g : Multiplicative k) (hg : g ≠ 1) :
    let H := ReferenceExample.frame g
    let F := unitFactor H (loop true)
    let L := layout (loop true) sample
    (F.frame H).delta (.inl ()) ≠ 0 ∧
      Transversal.family k L F.selection (F.linear k (scalar_linear k))
        ((F.fixed_iff H sample.P).mpr (fixed_loop g)) = ∅ ∧
      ∀ S : Set L.Candidate,
        Minimal (fun U => Nonempty (Repair (F.frame H) L U)) S ↔ S = ∅ := by
  intro H F L
  have hz := (split_demand k g hg).2
  have hf := (F.fixed_iff H sample.P).mpr (fixed_loop g)
  exact ⟨(split_demand k g hg).1,
    Transversal.family_zero k L F.selection (F.linear k (scalar_linear k)) hf hz,
    Transversal.minimal_zero k L F.selection (F.linear k (scalar_linear k)) hf
      (shape_finite (loop true) cells_isFinite) hz⟩

end SHIGURE.Ariadne.Subdivision
