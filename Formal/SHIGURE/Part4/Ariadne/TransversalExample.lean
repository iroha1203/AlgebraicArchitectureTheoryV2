import Formal.SHIGURE.Part4.Ariadne.TransversalRepair
import Formal.SHIGURE.Part4.Ariadne.DemandExample

/-! # The scope must detect the second loop in Theorem 11.8 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CellExample Transversal
universe u
variable (k : Type u) [Field k] (g : Multiplicative k)

/-- For a nonidentity comparison the empty scope misses a support,
but allowing all candidates hits every support of the same family. -/
theorem loop_transversals (hg : g ≠ 1) :
    let W := family k layout (selection (Multiplicative k)) (scalar_linear k) (fixed_loop g)
    ∅ ∉ transversals W ∧ Set.univ ∈ transversals W := by
  intro W
  have h := Transversal.repair_iff k layout (selection (Multiplicative k))
    (scalar_linear k) (fixed_loop g) cells_isFinite
  refine ⟨fun he => ?_, (h Set.univ).mp ⟨repair g⟩⟩
  obtain ⟨A⟩ := (h ∅).mpr he
  exact (no_repair g hg).false A

end SHIGURE.Ariadne.ReferenceExample
