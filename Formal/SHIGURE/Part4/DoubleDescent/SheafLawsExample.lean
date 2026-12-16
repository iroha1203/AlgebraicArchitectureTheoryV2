import Formal.SHIGURE.Part4.DoubleDescent.SheafLawsModels
import Formal.SHIGURE.Part4.DoubleDescent.SheafLawsCopying
import Formal.SHIGURE.Part4.DoubleDescent.SheafCoverExample

/-! # Local existence on the two charts of Theorem 10.3 -/

open AlgebraicGeometry CategoryTheory

noncomputable section
namespace SHIGURE.SheafLaws.Example
open Copying SheafCover.Example

/-- Require a witness satisfying one of two alternatives. -/
def witnessLaw (p : Formula names [()]) : Law names :=
  ⟨[], .truth, .ex (s := ()) (.conj .truth (.disj .falsehood p))⟩

/-- The same signature and a single given witness condition. -/
def problem (p : Formula names [()]) : Theory :=
  ⟨names, Unit, fun _ => witnessLaw p⟩

/-- Both labels give witnesses for truth. -/
theorem yes : (witnessLaw .truth).Holds labels :=
  fun _ _ => ⟨true, trivial, Or.inr trivial⟩

/-- Neither label can witness falsehood. -/
theorem no : ¬ (witnessLaw .falsehood).Holds labels := by
  intro h
  obtain ⟨_, _, h'⟩ := h Assignment.empty trivial
  exact h'.elim id id

variable (S : Scheme.{0})

/-- The same constant structure belongs to just one of the two model categories. -/
theorem contrast [Nonempty S] :
    lawful (problem .truth) S (constantStructure S labels) ∧
      ¬ lawful (problem .falsehood) S (constantStructure S labels) :=
  ⟨fun _ => constantStructure_holdsLaw labels _ yes, fun h =>
    no ((constantStructure_holdsLaw_iff (S := S) labels _).mp (h ()))⟩

/-- The witness condition is detected on the actual double cover. -/
theorem charts_contrast [Nonempty S] :
    onCharts (problem .truth) (cover S) (datum S) ∧
      ¬ onCharts (problem .falsehood) (cover S) (datum S) :=
  ⟨fun _ => (contrast S).1, fun h => (contrast S).2 (h false)⟩

/-- These charts supply copying models even on the empty scheme. -/
theorem copying_yes : copied (problem .truth) (cover S) (datum S) :=
  fun _ => ⟨isZariskiSplit_constant (problem .truth) ⟨labels, fun _ => yes⟩,
    fun _ => constantStructure_holdsLaw labels _ yes⟩

/-- The impossible witness prevents the same charts from being copying
models on a nonempty scheme. -/
theorem copying_contrast [Nonempty S] :
    copied (problem .truth) (cover S) (datum S) ∧
      ¬ copied (problem .falsehood) (cover S) (datum S) :=
  ⟨copying_yes S, fun h => (contrast S).2 (h false).2⟩

/-- The positive data enter the copying model gluing of Chapter 4. -/
def model : (zariskiCopyingProperty (problem .truth) S).FullSubcategory :=
  StructureCharts.glueModel (datum S).coherent (copying_yes S)

/-- The glued structure still distinguishes the two witness requirements. -/
theorem recovered_contrast [Nonempty S] :
    lawful (problem .truth) S (model S).obj ∧
    ¬ lawful (problem .falsehood) S (model S).obj ∧
    ¬ zariskiCopyingProperty (problem .falsehood) S (model S).obj :=
  ⟨(model S).property.2,
    fun h => (charts_contrast S).2
      ((glue_lawful_iff (problem .falsehood) (cover S) (datum S)).mp h),
    fun h => (copying_contrast S).2
      ((glue_copying_iff (problem .falsehood) (cover S) (datum S)).mp h)⟩

/-- A noninvertible local endomorphism survives as a copying model map. -/
def onModel : model S ⟶ model S :=
  ObjectProperty.homMk (SheafCover.globalMap (collapse S))

/-- The model map still collapses both labels. -/
theorem onModel_not_isIso [Nonempty S] : ¬ IsIso (onModel S) := by
  intro h
  exact (recovered S).2 ((zariskiCopyingProperty (problem .truth) S).ι.map_isIso (onModel S))

end SHIGURE.SheafLaws.Example
