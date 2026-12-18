import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentVisible
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentPreserve
import Formal.SHIGURE.Part1.DeclarationFragments

/-! # All finite closed fragments in Theorem 13.2 -/

noncomputable section
namespace SHIGURE.Fragments
universe u v w t r z
open CategoryTheory DeclarationContext StrictMatching
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}

open FiniteFragment

variable (hc : HasFiniteClosure U)

/-- Use actual containment of the finite closed subcontexts. -/
def finiteOrder : Preorder (cover U hc).Index :=
  Preorder.lift (cover U hc).piece

attribute [local instance] finiteOrder

/-- The empty fragment and finite unions supply filteredness. -/
theorem finite_filtered : Filtered (cover U hc) where
  inhabited := ⟨empty U⟩
  mono := fun _ _ a => a
  later := fun i j => directed U i j

/-- Ordinary models with all their maps form the limit over finite fragments. -/
def finiteLimit : Limits.IsLimit (cone (finite_filtered hc)) :=
  limit (finite_filtered hc)

/-- In particular this gives (13.1) for any chosen limit of this diagram. -/
def finiteComparison {s : Limits.Cone (diagram (finite_filtered hc))} (p : Limits.IsLimit s) :
    Cat.of (Native U) ≅ s.pt := comparison s p

/-- Each finitely supported local test can be inspected on a finite
fragment. Hence both fixed and admissible conditions are detected. -/
theorem finite_visible (R : Rules.{u,v} P)
    (hf : ∀ i, (R.support i).declarations.Finite) : R.visible (cover U hc) :=
  R.visible_of_finite_support (finite_filtered hc) hf

end SHIGURE.Fragments
