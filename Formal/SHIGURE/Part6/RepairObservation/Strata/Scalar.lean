import Formal.SHIGURE.Part6.RepairObservation.Specialization.Example
import Formal.SHIGURE.Part6.RepairObservation.Strata.Network
import Formal.SHIGURE.Part6.RepairObservation.Strata.Optimum

/-! # The single question of Example 21.14 in the general rank problem

## Implementation notes

Use the full matrix data of the earlier loop example, including the
known rows and selected columns. A singleton block returns one scalar.
The only permitted column is the correction of the movable edge.
-/

noncomputable section
namespace SHIGURE.Ariadne.Specialization

open Matrix Regular RepairCharts Query Query.Decision
variable {k F : Type*} [Field k] [Field F] (φ : Base k →+* F)

/-- A single question consisting of the single primitive evaluation. -/
def oneRow (_ : Unit) (_ : Unit) : Unit := ()

/-- The specialized system used by the common stratification. -/
abbrev system := ((family k).equations layout Set.univ).map φ

/-- All the scalar inputs of Example 21.14 are actual known inputs. -/
def point (v : F) : (system φ).inputs :=
  ⟨fun _ => v, by
    rw [system, ← Data.equations_map]
    exact (((family k).change φ).query_input layout Set.univ _).mpr (valid φ _)⟩

/-- Every matrix input is recovered by reading the unique coordinate. -/
theorem point_eq (x : (system φ).inputs) : point φ (x.val ()) = x :=
  Subtype.ext (funext fun i => congrArg x.val (Subsingleton.elim () i))

/-- The actual answer in the general family is the scalar t v. -/
theorem system_reply (x : (system φ).inputs) (j d : Unit) :
    (system φ).ask oneRow j x d = φ (parameter k) * x.val () := by
  change ((((family k).equations layout Set.univ).map φ).O *ᵥ x.val) () = _
  rw [← Data.equations_map, ← reply_eq φ ()]
  have e : x.val = fun _ => x.val () := congrArg Subtype.val (point_eq φ x).symm
  exact (((family k).change φ).observations_apply x.val ()).trans
    (congrArg (fun v => ((family k).change φ).network.read v (((family k).change φ).probe ())) e)

/-- The full system has a solution exactly when the scalar equation has one. -/
theorem system_solvable (x : (system φ).inputs) :
    (system φ).problem.Solvable x.val ↔ ∃ h, Fits φ (x.val ()) h := by
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h column, (fits_iff φ _ _).mpr ((equation_iff φ x.val h).mp hh)⟩
  · rintro ⟨h, hh⟩
    exact ⟨fun _ => h, (equation_iff φ x.val (fun _ => h)).mpr ((fits_iff φ _ h).mp hh)⟩

/-- The feasibility answer is exactly the original Boolean predicate. -/
theorem system_decision (x : (system φ).inputs) (z : Bool) :
    (system φ).decision x z ↔ Decides φ (x.val ()) z :=
  iff_congr Iff.rfl (system_solvable φ x)

/-- Reading the sole column turns any valid numerical answer into the
earlier scalar answer, including the failure symbol. -/
theorem system_numerical (x : (system φ).inputs) (z : Option (Columns Unit layout Set.univ → F)) :
    (system φ).numerical x z ↔ Corrects φ (x.val ()) (z.map (fun h => h column)) := by
  cases z with
  | none => exact (system_solvable φ x).not
  | some h => exact (equation_iff φ x.val h).trans (fits_iff φ _ _).symm

/-- The soluble branch applies everywhere, even at the origin. -/
theorem system_feasible : (system φ).Feasible :=
  ⟨point φ 0, (system_solvable φ _).mpr ⟨0, fits_zero φ⟩⟩

end SHIGURE.Ariadne.Specialization
