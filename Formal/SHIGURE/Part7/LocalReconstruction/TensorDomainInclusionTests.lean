import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainInclusionExamples
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainInclusionFunctors

/-! # Joint Law tests and the actual coefficient functor over the integers

## Implementation notes

Keep the tensor unit equation and both declarations fixed. Changing only
the partial domain can then invalidate the implication in both modes.
Reduction modulo two separates the two permissions for scalar change on
the same positive model of Theorem 22.2a(1).
-/

noncomputable section

namespace SHIGURE.Reconstruction.TensorDomains.IntegerTests

open CategoryTheory Inclusions

/-- A tensor unit equation and a genuine relation-to-domain clause. -/
def joint : Laws ℤ signature where
  Equation := Unit
  equation _ := ⟨.unit, .unit, .id _, .id _⟩
  Inclusion := Unit
  inclusion _ := inclusion

/-- Both modes accept the full-domain test and reject the zero-domain test. -/
theorem joint_models (m : Mode) :
    valid joint m ℤ (table ⊤ ⊤).assemble ∧ ¬ valid joint m ℤ (table ⊤ ⊥).assemble :=
  ⟨⟨fun _ => same_ordinary.2.1, fun _ => rfl, fun _ => inclusion_models.1⟩,
    fun h => inclusion_models.2.1 (h.2.2 ())⟩

/-- The same distinction can be made before taking the assembly functor. -/
theorem joint_tables (m : Mode) :
    conditions joint m ℤ (table ⊤ ⊤) ∧ ¬ conditions joint m ℤ (table ⊤ ⊥) :=
  ⟨(conditions_iff _ _ _ _).mpr (joint_models m).1,
    fun h => (joint_models m).2 ((conditions_iff _ _ _ _).mp h)⟩

/-- Reduction modulo two cannot be used as a flat coefficient map. -/
theorem rejects_reduction :
    ¬ (Mode.flat = .flat → Module.Flat ℤ (ZMod 2)) := fun h => nonflat (h rfl)

/-- Both coefficient constructions apply to this particular Law table at
the nonflat reduction, and their outputs are isomorphic as Law tables. -/
def reduction :
    (presentedTables joint .split ℤ (ZMod 2) (by intro h; cases h)).obj
        ⟨table ⊤ ⊤, (joint_tables .split).1⟩ ≅
      (tables joint .split ℤ (ZMod 2) (by intro h; cases h)).obj
        ⟨table ⊤ ⊤, (joint_tables .split).1⟩ :=
  (comparison joint .split ℤ (ZMod 2) (by intro h; cases h)).app _

end SHIGURE.Reconstruction.TensorDomains.IntegerTests
