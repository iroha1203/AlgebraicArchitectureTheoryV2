import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTotalConsumers

/-! # Local coefficient admission for original retained specified models -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained.RawLocal
open CategoryTheory Opposite TensorRealization
universe u j h x
variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) (U : A.ContextFamily)
  (names : ∀ i, Subsignature K (A.presentation i).signature)

/-- The shared primitive names retained in the selected context. -/
private abbrev localNames (i : J) :=
  RetainedPointwise.Specified.retainedNames (K := RawShared.presentation (k := k) K)
    (names i) (U.val i)

/-- The actual restriction of the original raw diagram to the retained names. -/
private abbrev localData (R : CommAlgCat.{u} k)
    (raw : TensorDomainStructure.Diagrams R K) (i : J) :=
  RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K)
    (names i) (U.val i) R raw

/-- Every original retained model proves coefficient admission of its entire fixed local datum. -/
theorem local_admission (R : CommAlgCat.{u} k)
    (raw : TensorDomainStructure.Diagrams R K) (i : J)
    (Y : FixedRetained.Models A U names R raw i) :
    (localData A U names R raw i).AdmitsBaseChange :=
  originalFixedData_admissible (P := (U.val i).selected)
    (localNames A U names i) R (localData A U names R raw i) Y

/-- Failure of admission at an index implies that its original retained fiber is empty. -/
theorem local_isEmpty (R : CommAlgCat.{u} k)
    (raw : TensorDomainStructure.Diagrams R K) (i : J)
    (invalid : ¬ (localData A U names R raw i).AdmitsBaseChange) :
    IsEmpty (FixedRetained.Models A U names R raw i) :=
  originalFixedData_isEmpty (P := (U.val i).selected)
    (localNames A U names i) R (localData A U names R raw i) invalid

/-- The original local diagram with coefficient admission derived from the model. -/
def admittedOfModel (R : CommAlgCat.{u} k)
    (raw : TensorDomainStructure.Diagrams R K) (i : J)
    (Y : FixedRetained.Models A U names R raw i) :
    AdmissibleDiagrams R
      (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (U.val i)).selected.signature :=
  ⟨localData A U names R raw i, local_admission A U names R raw i Y⟩

/-- All models at the same index yield the same admitted local diagram. -/
theorem admittedOfModel_independent (R : CommAlgCat.{u} k)
    (raw : TensorDomainStructure.Diagrams R K) (i : J)
    (Y Z : FixedRetained.Models A U names R raw i) :
    admittedOfModel A U names R raw i Y = admittedOfModel A U names R raw i Z :=
  ObjectProperty.FullSubcategory.ext rfl

/-- Attaching local admission preserves the entire original fixed model category. -/
def localAdmissionEquivalence (R : CommAlgCat.{u} k)
    (raw : TensorDomainStructure.Diagrams R K) (i : J)
    (witness : FixedRetained.Models A U names R raw i) :
    AdmissibleFixedModels (P := (U.val i).selected) (localNames A U names i) R
        (admittedOfModel A U names R raw i witness) ≌
      FixedRetained.Models A U names R raw i :=
  originalFixedEquivalence (P := (U.val i).selected) (localNames A U names i) R
    (admittedOfModel A U names R raw i witness)

/-- Every independent row model is literally recovered by the existing counit readback. -/
theorem local_model_roundtrip (R : CommAlgCat.{u} k)
    (raw : TensorDomainStructure.Diagrams R K) (i : J)
    (witness Z : FixedRetained.Models A U names R raw i) :
    let E := localAdmissionEquivalence A U names R raw i witness
    E.functor.obj (E.inverse.obj Z) = Z :=
  NativeFixedReduct.forget_withProperty
    (admissibleFixedReduct (P := (U.val i).selected) (localNames A U names i) R)
    (admittedOfModel A U names R raw i witness) Z

/-- No native H, invertible or otherwise, is changed by attaching and forgetting admission. -/
theorem local_map_roundtrip (R : CommAlgCat.{u} k)
    (raw : TensorDomainStructure.Diagrams R K) (i : J)
    (witness : FixedRetained.Models A U names R raw i)
    {X Y : FixedRetained.Models A U names R raw i} (H : X ⟶ Y) :
    let E := localAdmissionEquivalence A U names R raw i witness
    (E.functor.map (E.inverse.map H)).val = H.val := rfl

/-- The same actual endpoint comparison and its inverse are both recovered. -/
theorem local_comparison_roundtrip (R : CommAlgCat.{u} k)
    (raw : TensorDomainStructure.Diagrams R K) (i : J)
    (witness : FixedRetained.Models A U names R raw i)
    {X Y : FixedRetained.Models A U names R raw i} (α : X ≅ Y) :
    let E := localAdmissionEquivalence A U names R raw i witness
    ((E.inverse ⋙ E.functor).mapIso α).hom.val = α.hom.val ∧
      ((E.inverse ⋙ E.functor).mapIso α).inv.val = α.inv.val := ⟨rfl, rfl⟩

/-- Native coefficient extension on the entire original fixed local category,
with admission generated from any model in that category. -/
def localCoefficientChange {R S : CommAlgCat.{u} k} (b : R ⟶ S)
    (raw : TensorDomainStructure.Diagrams R K) (i : J)
    (witness : FixedRetained.Models A U names R raw i) :
    FixedRetained.Models A U names R raw i ⥤
      Specified.FixedModels (P := (U.val i).selected) (localNames A U names i) S
        ((admissibleDataChange b).obj (admittedOfModel A U names R raw i witness)).obj :=
  originalFixedCoefficientChange (localNames A U names i) b
    (admittedOfModel A U names R raw i witness)

/-- The local coefficient functor acts by the original native object and map functor. -/
theorem localCoefficientChange_forget {R S : CommAlgCat.{u} k} (b : R ⟶ S)
    (raw : TensorDomainStructure.Diagrams R K) (i : J)
    (witness : FixedRetained.Models A U names R raw i) :
    localCoefficientChange A U names b raw i witness ⋙ Functor.Fiber.fiberInclusion =
      Functor.Fiber.fiberInclusion ⋙ Specified.coefficientChange (U.val i).selected b := rfl

/-- For every raw datum and every index, either the original local category
is empty or native scalar extension acts on its entire fixed fiber. -/
theorem local_coefficient_exhaustive {R S : CommAlgCat.{u} k} (b : R ⟶ S)
    (raw : TensorDomainStructure.Diagrams R K) (i : J) :
    IsEmpty (FixedRetained.Models A U names R raw i) ∨
      ∃ admitted : (localData A U names R raw i).AdmitsBaseChange,
      ∃ C : FixedRetained.Models A U names R raw i ⥤
          Specified.FixedModels (P := (U.val i).selected) (localNames A U names i) S
            ((admissibleDataChange b).obj ⟨localData A U names R raw i, admitted⟩).obj,
        ∃ objects : ∀ X, (C.obj X).val =
            (Specified.coefficientChange (U.val i).selected b).obj X.val,
        ∀ {X Y} (H : X ⟶ Y),
          (C.map H).val ≫ eqToHom (objects Y) =
            eqToHom (objects X) ≫ (Specified.coefficientChange (U.val i).selected b).map H.val := by
  classical
  by_cases admitted : (localData A U names R raw i).AdmitsBaseChange
  · refine Or.inr ⟨admitted,
      originalFixedCoefficientChange (P := (U.val i).selected) (localNames A U names i)
        b ⟨localData A U names R raw i, admitted⟩, (fun _ => rfl), ?_⟩
    intro X Y H
    simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using
      (originalFixedCoefficientChange_map (P := (U.val i).selected)
        (localNames A U names i) b ⟨localData A U names R raw i, admitted⟩ H)
  · exact Or.inl (local_isEmpty A U names R raw i admitted)

end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained.RawLocal

end
