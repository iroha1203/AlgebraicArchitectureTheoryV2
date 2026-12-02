import Formal.SHIGURE.Part2.Recovery.LocalDisjunction
import Formal.SHIGURE.Part3.SemanticChanges.CopyingOriginalEvaluation

/-!
# Functional and multivalued section predicates over the integers

The Boolean structure with two designated values satisfies the Law of
the two-value example. Its copied sections over the identity test of
the integer spectrum distinguish the graph of a variable from truth.
-/

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

namespace SHIGURE.SemanticChanges.CopyingPrograms.BooleanSections

open Copying

/-- The two designated values satisfy their original covering disjunction. -/
abbrev theory : Theory.{0} := ⟨twoValueSignature, Unit, fun _ => twoValueLaw⟩

/-- The admitted copying model of the Boolean structure over the integer spectrum. -/
def model : CopyingTheory.Models theory (Spec (CommRingCat.of ℤ)) :=
  (constantCopyingModelFunctor theory ℤ).obj ⟨twoValueStructure, fun _ => twoValueLaw_native⟩

/-- The identity test sees both constant sections on the same base scheme. -/
abbrev test := Over.mk (𝟙 (Spec (CommRingCat.of ℤ)))

/-- The constant section with the chosen Boolean label. -/
def label (b : Bool) : (model.obj.carrier PUnit.unit).val.obj (op test) :=
  nativeState _ test (ULift.up b)

/-- At the zero prime the two Boolean sections have distinct values. -/
private theorem labels_ne : label false ≠ label true := by
  intro h
  let p : PrimeSpectrum ℤ := ⟨⊥, Ideal.isPrime_bot⟩
  exact Bool.false_ne_true (congrArg (fun f : LocallyConstant test.left (ULift.{0} Bool) => (f p).down) h)

/-- The input consists of the one free variable assigned the false section. -/
def input : (sheafTuple model.obj.carrier [PUnit.unit]).val.obj (op test) :=
  Assignment.cons (X := fun s => (model.obj.carrier s).val.obj (op test)) (label false) Assignment.empty

/-- The written variable returns precisely its own input section. -/
abbrev variableTerm : Term theory.signature [PUnit.unit] PUnit.unit := .var .here

/-- The false section lies in the original variable graph above this input. -/
theorem sectionGraph_false :
    SectionGraph model.obj (model.obj.interpretFormula variableTerm.graph) (op test) input (label false) :=
  rfl

/-- The true section does not lie in that same graph above the false input. -/
theorem not_sectionGraph_true :
    ¬ SectionGraph model.obj (model.obj.interpretFormula variableTerm.graph) (op test) input (label true) :=
  fun h => labels_ne h

/-- The variable graph is functional at every test of the copying model. -/
theorem functional_variable : Functional model.obj (model.obj.interpretFormula variableTerm.graph) :=
  graph_functional model variableTerm

/-- The full subsheaf contains two distinct outputs above the same input. -/
theorem not_functional_truth :
    ¬ Functional model.obj (Γ := [PUnit.unit]) (s := PUnit.unit) SheafPredicate.truth := by
  intro h
  exact labels_ne (h (op test) input (label false) (label true)
    (SheafPredicate.mem_truth _ _) (SheafPredicate.mem_truth _ _))

end SHIGURE.SemanticChanges.CopyingPrograms.BooleanSections
