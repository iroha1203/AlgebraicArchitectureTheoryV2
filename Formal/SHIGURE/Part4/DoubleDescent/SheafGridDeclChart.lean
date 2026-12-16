import Formal.SHIGURE.Part4.DoubleDescent.SheafGridTests

/-! # Declaration descent on all coefficient opens in Theorem 10.6

## Implementation notes

The grid indexes cells by declaration piece first. Each single descent
comparison has the open fixed. Regrouping both the local objects and
their transition squares by evaluation keeps the actual markings of
Definition 10.4. An arbitrary equivalence between the two products would
require transporting the declaration tests and identifying the markings.
-/

noncomputable section
namespace SHIGURE.SheafGrid
open AlgebraicGeometry CategoryTheory Copying DeclarationContext.Selected SheafCover
  SheafCover.Nerve SheafSupport SheafBridge WholeContext.Presentation
universe u v w t a b c d
variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (K : DeclarationCover U)

/-- The vertical tests of Definition 10.4 are the given declaration
equations on each open, with the same underlying transition squares. -/
private def groupChecked :
    (∀ a, ((presentation (C.X a) P).valid K).FullSubcategory) ⥤
      (vertical C K).FullSubcategory where
  obj A := ⟨(groupDeclarations C K).obj (fun a => (A a).obj), fun a => (A a).property⟩
  map f := ObjectProperty.homMk ((groupDeclarations C K).map (fun a => (f a).hom))

/-- Each square in the declaration step of Theorem 10.6 is recovered
by evaluating at the corresponding open, also for noninvertible maps. -/
private def groupCheckedFullyFaithful : (groupChecked C K).FullyFaithful where
  preimage f := fun a => ObjectProperty.homMk ((atOpen C K a).map f.hom)
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- Evaluation also recovers every tested family of declaration charts. -/
private theorem groupChecked_equiv : (groupChecked C K).IsEquivalence where
  faithful := (groupCheckedFullyFaithful C K).faithful
  full := (groupCheckedFullyFaithful C K).full
  essSurj := (groupChecked C K).essSurj_of_surj fun A =>
    ⟨fun a => ⟨(atOpen C K a).obj A.obj, A.property a⟩, rfl⟩

/-- For the declaration-first order of Theorem 10.6, restrict the
structures on each open to every piece of the declaration cover. -/
def declChart : Charts C (signature U) ⥤ (vertical C K).FullSubcategory :=
  Functor.pi (fun a : C.I₀ => (presentation (C.X a) P).compare K) ⋙ groupChecked C K

/-- Evaluation retains the single declaration comparison, including its
transition isomorphism at each pair of pieces in Definition 10.4. -/
theorem declChart_at (A : Charts C (signature U)) (a : C.I₀) :
    (atOpen C K a).obj ((declChart C K).obj A).obj =
      (((presentation (C.X a) P).compare K).obj (A a)).obj := rfl

/-- The chart part of Theorem 10.6 follows from declaration descent
on each member of the given open cover. -/
theorem declChart_equiv : (declChart C K).IsEquivalence := by
  letI : ∀ a : C.I₀, ((presentation (C.X a) P).compare K).IsEquivalence :=
    fun a => SheafSupport.compare_equiv (C.X a) K
  letI := groupChecked_equiv C K
  unfold declChart
  infer_instance

end SHIGURE.SheafGrid
