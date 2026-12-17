import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sheaves.LocalPredicate

/-! # The constant sheaf on the real line for Section 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Observation.Line
open CategoryTheory TopCat TopologicalSpace Opposite
universe u
variable (k : Type u)

/-- The ambient real line with its usual topology. -/
abbrev line := TopCat.of ℝ

/-- The open complement of zero. -/
def punctured : Opens line := ⟨{x : ℝ | x ≠ 0},isClosed_singleton.isOpen_compl⟩

/-- Realize the constant sheaf by continuous maps into the discrete
coefficient space, so restriction is evaluation on the included points. -/
def constant : Sheaf (Type u) line := by
  letI : TopologicalSpace k := ⊥
  exact subsheafToTypes (continuousLocal line k)

/-- Sections of the actual sheaf on an open. -/
abbrev Sections (W : Opens line) := (constant k).presheaf.obj (op W)

/-- The discrete continuous-map model gives exactly the locally constant functions. -/
def sections (W : Opens line) : Sections k W ≃ LocallyConstant W k := by
  letI : TopologicalSpace k := ⊥
  letI : DiscreteTopology k := ⟨rfl⟩
  exact
    { toFun := fun f => ⟨f.val,(IsLocallyConstant.iff_continuous _).mpr f.property⟩
      invFun := fun f => ⟨f,f.continuous⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Restriction from the connected whole to the two open half-lines. -/
def restriction : Sections k ⊤ → Sections k punctured :=
  (constant k).presheaf.map (homOfLE (le_top : punctured ≤ ⊤)).op

/-- Read that restriction at an arbitrary nonzero real point. -/
theorem restriction_apply (f : Sections k ⊤) (x : punctured) :
    sections k punctured (restriction k f) x = sections k ⊤ f ⟨x.val,trivial⟩ := rfl

end SHIGURE.Ariadne.Observation.Line
