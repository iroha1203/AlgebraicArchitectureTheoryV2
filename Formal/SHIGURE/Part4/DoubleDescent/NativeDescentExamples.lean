import Formal.SHIGURE.Part4.DoubleDescent.NativeDescentCarrier
import Formal.SHIGURE.Part4.DoubleDescent.NativeDescentMaps
import Formal.SHIGURE.Part1.ContextExamples

/-! # A noninvertible map and an incompatible pair in native descent -/

noncomputable section
namespace SHIGURE.Inclusion.Native.Example
open CategoryTheory DeclarationContext Chapter3.OmittedLaw

/-- Assembly recovers the nonidentity idempotent of Chapter 3 exactly. -/
theorem recover :
    assemble primitiveCover ((comparison primitiveCover).map collapse) = collapse ∧
    ¬ IsIso collapse := by
  refine ⟨(homEquiv primitiveCover).symm_apply_apply collapse, fun h => ?_⟩
  have e : collapse ≫ collapse = collapse := by
    apply Models.hom_ext
    intro s hs x
    rfl
  apply collapse_ne_id
  exact (cancel_mono collapse).mp (e.trans (Category.id_comp _).symm)

/-- The same collapse cannot be combined with identity on the second patch. -/
theorem reject :
    ¬ ∃ f : (comparison primitiveCover).obj primitiveModel ⟶
        (comparison primitiveCover).obj primitiveModel,
      f.app false = (DeclarationContext.res (primitiveCover.subset false)).map collapse ∧
        f.app true = 𝟙 _ := by
  rintro ⟨f, left, right⟩
  exact different_arrows_no_match ⟨matchingMap primitiveCover f, left, right⟩

/-- The chosen carrier retains both Boolean values even though the
structure map above collapses them. -/
theorem retained_two :
    Nontrivial (carrier primitiveCover ((comparison primitiveCover).obj primitiveModel) ()) := by
  have hm : Declaration.sort () ∈ (primitiveCover.piece false).declarations := Or.inl rfl
  let t := identify primitiveCover ((comparison primitiveCover).obj primitiveModel) () hm
  have e : (pieceModel primitiveCover ((comparison primitiveCover).obj primitiveModel)
      false).obj.carrier () = Bool :=
    (primitiveModel.obj.restrict_carrier (primitiveCover.subset false) hm).trans
      (((ContextStructure.ofStructure whole constants).restrict_carrier
        (Set.subset_univ _) sort_covered).trans
        (selectedCarrier_kept (U := whole) constants.carrier (Set.mem_univ _)))
  exact ((Equiv.cast e.symm).trans t).injective.nontrivial

end SHIGURE.Inclusion.Native.Example
