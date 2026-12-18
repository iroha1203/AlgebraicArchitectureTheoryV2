import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolTerminal
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolOne
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolKernelMap

/-! # The finite cohomology tower in Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory HomologicalComplex Exhaustion Exhaustion.Equations
open Exhaustion.Equations.Protocol SemanticChanges.AffineProtocol.FiniteFragment
namespace Prefix
variable (n : ℕ)

/-- The actual complex at the n-th stage of the exhaustion. -/
abbrev level := regrade.obj (part (prefixStage ℤ) n)

/-- The actual adjacent cochain projection. -/
abbrev restriction : level (n+1) ⟶ level n :=
  regrade.map (transition (prefixStage ℤ) n)

/-- The finite first cohomology vanishes, even at stage zero. -/
theorem vanishes : Subsingleton ((level n).homology 1) :=
  Pair.trivial_one (matrix n) (onto n)

/-- Degree-zero cohomology is the terminal integer, additively. -/
def terminalIso : (level n).homology 0 ≃+ ℤ :=
  (Pair.kernel (matrix n)).trans (coordinate n)

/-- The induced maps double the terminal integer in the homogeneous tower. -/
theorem doubles (q : (level (n+1)).homology 0) :
    terminalIso n (homologyMap (restriction n) 0 q) = 2 * terminalIso (n+1) q := by
  have h := Pair.kernel_map _ _ _ _ (res_local (prefixStage ℤ) (Nat.le_succ n)) q
  exact (congrFun h ⟨n,Nat.le_refl n⟩).trans
    (twice (n+1) (Pair.kernel _ q) n (Nat.lt_succ_self n))

end Prefix

end SHIGURE.Protocol
