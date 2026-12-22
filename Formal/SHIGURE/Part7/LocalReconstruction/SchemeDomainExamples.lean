import Formal.SHIGURE.Part4.DoubleDescent.DomainLawsExample
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainReconstruction

/-! # Testing the two section conditions over the integers

## Implementation notes

Use the two nullary slots on Spec ℤ. Changing the domain embedding from the
identity of the structure sheaf to zero violates injectivity. Replacing
the two frames instead leaves both embeddings injective. In the
valid category the zero linear comparison between different partial values
still exists, and reading its section graphs does not make it invertible.
-/

noncomputable section

namespace SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.Example

open CategoryTheory AlgebraicGeometry
open SHIGURE.TensorMono.Example (line)
open SHIGURE.TensorDomains.Example (sig candidate contrast collapse collapse_not_iso)

/-- The tests separate a valid presentation from one whose domain collapses. -/
theorem section_tests :
    tests _ sig (TensorTables.read (candidate (𝟙 line))) ∧
    ¬ tests _ sig (TensorTables.read (candidate 0)) :=
  ⟨(tests_read _).mpr contrast.1, mt (tests_read _).mp contrast.2⟩

/-- Keep the two embeddings and the value on the partial domain, while
using the zero map for the identification with the input tensor. -/
def zeroFrames : SHIGURE.TensorDomains.Presentation (Spec (CommRingCat.of ℤ)) sig :=
  let A := candidate (𝟙 line)
  ⟨{ A.obj with
      total := fun
        | .inl o => nomatch o
        | .inr (.inl _) => 0
        | .inr (.inr d) => A.obj.total (.inr (.inr d)) }, A.property⟩

/-- The two inclusion tests alone miss a failure of the input comparison. -/
theorem frame_test :
    (∀ d U, Function.Injective ((injection (TensorTables.read zeroFrames) d).app U)) ∧
    ¬ tests _ sig (TensorTables.read zeroFrames) := by
  constructor
  · intro d
    rw [injective_iff]
    change Mono (SHIGURE.TensorDomains.embed (TensorTables.read zeroFrames).assemble d)
    rw [TensorTables.assemble_read]
    exact (contrast.1 d).2
  · rw [tests_read, DomainCover.valid_iff]
    intro h
    have hi : IsIso (0 : line ⟶ line) := (h (.inl ())).1
    exact SHIGURE.TensorMono.Example.mono_contrast.2 (inferInstanceAs (Mono (0 : line ⟶ line)))

/-- An actual structure-preserving arrow survives as a non-isomorphism
on the reconstructed side. -/
theorem collapse_test :
    ¬ IsIso ((reading _ sig).map (SHIGURE.TensorDomains.extend collapse)) := by
  intro h
  have hi : IsIso ((reading _ sig ⋙ assembly _ sig).map
      (SHIGURE.TensorDomains.extend collapse)) := by
    rw [Functor.comp_map]
    infer_instance
  rw [reading_assembly] at hi
  exact collapse_not_iso hi

end SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.Example
