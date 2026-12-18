import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolGlobal
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolStageCohomology
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorSequence
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionEquationRecovery
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionEquationOnto

/-! # The actual left term of (13.2) for Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory HomologicalComplex Exhaustion Exhaustion.Equations
open Exhaustion.Equations.Protocol Milnor
namespace Prefix

/-- The Milnor sequence of the original restriction system at degree one. -/
abbrev exactRow :=
  milnor level restriction (fun n => regrade.map (projection (prefixStage ℤ) n))
    (integer_compatible _) (integer_onto _) (regrade_recovers _ _ _ _ (Equations.recovers _)) 1

/-- Construction 13.4 supplies the hypotheses of the short exact sequence. -/
theorem exact_row : exactRow.ShortExact :=
  milnor_exact _ _ _ _ _ _ _

/-- Every global class restricts to zero at every stage. -/
theorem hidden (b : ℕ → ℤ) (n : ℕ) :
    homologyMap (regrade.map (projection (prefixStage ℤ) n)) 1 (classMap b) = 0 := by
  haveI := vanishes n
  exact Subsingleton.elim (α := (level n).homology 1) _ _

/-- The original specified obstruction comes from the derived limit
in (13.2). This uses the actual comparison to stage cohomology. -/
theorem from_left (b : ℕ → ℤ) : ∃ x, exactRow.f x = classMap b := by
  apply ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    exact_row.exact (classMap b)).mp
  apply Subtype.ext
  funext n
  exact (milnor_apply level restriction (fun n => regrade.map (projection (prefixStage ℤ) n))
    (integer_compatible _) (integer_onto _) (regrade_recovers _ _ _ _ (Equations.recovers _))
    1 (classMap b) n).trans (hidden b n)

end Prefix

end SHIGURE.Protocol
