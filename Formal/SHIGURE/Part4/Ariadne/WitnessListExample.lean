import Formal.SHIGURE.Part4.Ariadne.WitnessListRepair
import Formal.SHIGURE.Part4.Ariadne.DemandExample

/-! # Testing the computed list on the two named loops of Theorem 11.8 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CellExample
universe u
variable (k : Type u) [Field k] [DecidableEq k] [Fintype layout.Candidate]
  [DecidableEq layout.Candidate]
  [∀ d : layout.Candidate, Fintype ((selection (Multiplicative k)).A d.val.2.1)]
  [Fintype (Module.Dual k (Demand.O k layout (selection (Multiplicative k)) (scalar_linear k)))]

/-- The finite dual filter rejects the empty scope and accepts full
permission for a nonidentity face comparison. -/
theorem passing_pair (g : Multiplicative k) (hg : g ≠ 1) :
    let P := WitnessList.permitted k layout (selection (Multiplicative k))
      (scalar_linear k) (fixed_loop g)
    ∅ ∉ P ∧ Finset.univ ∈ P := by
  intro P
  have h := WitnessList.mem_permitted k layout (selection (Multiplicative k))
    (scalar_linear k) (fixed_loop g) cells_isFinite
  refine ⟨fun ha => ?_, (h Finset.univ).mpr ?_⟩
  · have hh := (h ∅).mp ha
    rw [Finset.coe_empty] at hh
    exact hh.elim (no_repair g hg).false
  · rw [Finset.coe_univ]
    exact ⟨repair g⟩

end SHIGURE.Ariadne.ReferenceExample
