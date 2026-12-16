import Formal.SHIGURE.Part4.DoubleDescent.NativeObjectTransport
import Formal.SHIGURE.Part1.ContextExamples

/-! # Testing Law reflection under a swap of the selected carriers -/

noncomputable section
namespace SHIGURE.Inclusion.Native.Example
open CategoryTheory DeclarationContext Chapter3.OmittedLaw

/-- The two interpretations are restricted to the same context of primitive symbols. -/
abbrev interpretation (M : Structure signature) : Models withoutLaw :=
  ⟨(ContextStructure.ofStructure whole M).restrict (Set.subset_univ _),
    fun n => (law_omitted n.val.val n.property).elim⟩

/-- Exchange the two Boolean values before reading the local interpretation. -/
def exchange (M : Structure signature) (h : M.carrier () = Bool) :
    ∀ s, Declaration.sort s ∈ withoutLaw.declarations →
      Bool ≃ (interpretation M).obj.carrier s := by
  rintro ⟨⟩ hs
  have e := (ContextStructure.ofStructure whole M).restrict_carrier
    (V := withoutLaw) (Set.subset_univ _) (s := ()) hs
  exact (Equiv.swap true false).trans (Equiv.cast
    (e.trans ((selectedCarrier_kept (U := whole) M.carrier (Set.mem_univ _)).trans h)).symm)

/-- The transported interpretation detects the truth of the original inverse Law. -/
theorem test (M : Structure signature) (h : M.carrier () = Bool) :
    (transported (interpretation M) (fun _ => Bool) (exchange M h)).obj.evaluation.satisfies
      inverseLaw inverseLaw_supported ↔ inverseLaw.Holds M :=
  (transport_law _ _ _ _ _).trans
    (((ContextStructure.ofStructure whole M).restrict_satisfies_iff
      (Set.subset_univ _) inverseLaw inverseLaw_supported).trans
      (ContextStructure.ofStructure_satisfies_iff whole M inverseLaw _))

/-- The two identity operations still satisfy the Law and the two
constant operations still fail it, with the same change of coordinates. -/
theorem swap_contrast :
    (transported (interpretation identities) (fun _ => Bool)
      (exchange identities rfl)).obj.evaluation.satisfies inverseLaw inverseLaw_supported ∧
    ¬ (transported (interpretation constants) (fun _ => Bool)
      (exchange constants rfl)).obj.evaluation.satisfies inverseLaw inverseLaw_supported :=
  ⟨(test identities rfl).mpr identities_hold_inverseLaw,
    fun h => constants_fail_inverseLaw ((test constants rfl).mp h)⟩

end SHIGURE.Inclusion.Native.Example
