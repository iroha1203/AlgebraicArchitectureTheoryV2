import Formal.SHIGURE.Part4.DoubleDescent.TensorGridTests

/-! # Declaration descent on the tensor charts of Theorem 10.6

## Implementation notes

On each fppf chart, the declaration comparison retains the prescribed
domain embeddings and their values. The grid orders
the indices by declaration piece. Regroup the tested families directly
so the identification at each cell is given by evaluation. An abstract
equivalence of products would require additional comparisons of these
identifications and their transition squares.
-/

noncomputable section
namespace SHIGURE.TensorGrid
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected TensorAxis TensorBridge WholeContext.Presentation
open DomainCover.Nerve (flat_fst flat_snd)
attribute [local instance] flat_fst flat_snd flat_member
universe u v w t a b c d
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (K : DeclarationCover U)

/-- For Definition 10.4, the declaration tests on the grid are exactly
the tests on each coefficient chart of the given cover. -/
private def groupChecked :
    (∀ a, ((retainedContext (C.X a) P).valid K).FullSubcategory) ⥤
      (vertical C K).FullSubcategory where
  obj A := ⟨(groupDeclarations C K).obj (fun a => (A a).obj), fun a => (A a).property⟩
  map f := ObjectProperty.homMk ((groupDeclarations C K).map (fun a => (f a).hom))

/-- Evaluation inverts the regrouping of all compatible tensor
maps of Definition 10.4, including noninvertible ones. -/
private def groupCheckedFullyFaithful : (groupChecked C K).FullyFaithful where
  preimage f := fun a => ObjectProperty.homMk ((atChart C K a).map f.hom)
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- In Theorem 10.6 the vertical tests recover a tested declaration
family on every coefficient chart by the same evaluation. -/
private theorem groupChecked_equiv : (groupChecked C K).IsEquivalence where
  faithful := (groupCheckedFullyFaithful C K).faithful
  full := (groupCheckedFullyFaithful C K).full
  essSurj := (groupChecked C K).essSurj_of_surj fun A =>
    ⟨fun a => ⟨(atChart C K a).obj A.obj, A.property a⟩, rfl⟩

/-- Compare the tensor models of Theorem 10.6 with their reducts
on the given declaration cover at each coefficient chart. -/
def declChart : Charts C U ⥤ (vertical C K).FullSubcategory :=
  Functor.pi (fun a : C.I₀ => (retainedContext (C.X a) P).compare K) ⋙ groupChecked C K

/-- Evaluation retains the declaration transitions of Definition 10.4
on the given partial models. -/
theorem declChart_at (A : Charts C U) (a : C.I₀) :
    (atChart C K a).obj ((declChart C K).obj A).obj =
      (((retainedContext (C.X a) P).compare K).obj (A a)).obj := rfl

/-- The declaration step of Theorem 10.6 uses single descent for
partial tensor models on every scheme in the coefficient cover. -/
theorem declChart_equiv : (declChart C K).IsEquivalence := by
  letI : ∀ a : C.I₀, ((retainedContext (C.X a) P).compare K).IsEquivalence :=
    fun a => retained_equiv (C.X a) K
  letI := groupChecked_equiv C K
  unfold declChart
  infer_instance

end SHIGURE.TensorGrid
