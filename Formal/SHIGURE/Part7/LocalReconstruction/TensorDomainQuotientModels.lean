import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainComparison
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainEquationChange
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainSpecified

/-! # The generator quotient in the model categories of Theorem 22.2a(1)

## Implementation notes

The comparison of the generator presentation with scalar tensors must
hold on the models themselves. First transport satisfaction through the
tensor structure isomorphism. In the split case use the induced
retractions, while for the specified-domain mode apply the tower test
at every further algebra to the partial domains alone. Requiring the
relation inclusions to split would change the category of Chapter 7.
Mathlib's `Functor.copyObj` then gives the action on all model arrows.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains

open CategoryTheory TensorRealization TensorDomainStructure

namespace Extension

variable {σ : Signature.{u}}

/-- The quotient construction preserves the uniform condition on partial domains
even when relation inclusions need not be preserved. -/
theorem presented_admits {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
    (A : Diagrams R σ) (a : A.AdmitsBaseChange) :
    (presented S A (fun p => a p S)).AdmitsBaseChange := by
  intro p T _ _
  letI : Algebra R T := ((algebraMap S T).comp (algebraMap R S)).toAlgebra
  letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  exact ((opTable A p).domain.change_admits_iff (T := T)
    (presentedInput S A (σ.partialArity p).inputs) (a p S)).mpr (a p T)

variable {k L : Type u} [CommRing k] (laws : L → TensorLaw k σ)
    (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] [Algebra R S]
    [IsScalarTower k R S]

/-- Scalar interpretation of every written Law holds on the generator classes
at the particular map supporting the given partial domains. -/
theorem presented_laws (A : EquationModels R laws) (a : Allows S A.obj) (l : L) :
    ((laws l).mapScalars (algebraMap k S)).holds (presented S A.obj a).toTensorStructure :=
  (RealizationFamilies.TensorLaw.holds_iff_of_iso _
    (PresentedExtension.structureIso S A.obj.toTensorStructure)).mpr (law_change R S laws A a l)

/-- The generator presentation, with every changed Law imposed at the new algebra. -/
def presentedFlatModel [Module.Flat R S] (A : EquationModels R laws) : EquationModels S laws :=
  ⟨presented S A.obj (flat S A.obj).2, presented_laws laws R S A (flat S A.obj).2⟩

/-- A component in the flat equation category directed toward the quotient. -/
private def flatLawAt [Module.Flat R S] (A : EquationModels R laws) :
    (flatLawChange R S laws).obj A ≅ presentedFlatModel laws R S A :=
  ObjectProperty.isoMk _ (quotientIso S A.obj (flat S A.obj).2).symm

/-- The full model functor for flat scalar maps, using only the presented modules. -/
def presentedFlatLaw [Module.Flat R S] : EquationModels R laws ⥤ EquationModels S laws :=
  (flatLawChange R S laws).copyObj (presentedFlatModel laws R S) (flatLawAt laws R S)

/-- The comparison on arbitrary Law models for the given flat map. -/
def flatLawNative [Module.Flat R S] : presentedFlatLaw laws R S ≅ flatLawChange R S laws :=
  ((flatLawChange R S laws).isoCopyObj (presentedFlatModel laws R S) (flatLawAt laws R S)).symm

/-- On local Law models the quotient and tensor changes are naturally isomorphic. -/
def flatLawComparison [Module.Flat R S] :
    ReadingTransport.transport (Equations.modelIso laws R) (Equations.modelIso laws S)
      (presentedFlatLaw laws R S) ≅ flatLawTables laws R S :=
  ReadingTransport.cell (Equations.modelIso laws R) (Equations.modelIso laws S)
    (flatLawNative laws R S)

/-- In the split mode the presentation satisfies both independent object predicates. -/
def presentedSplitModel (A : SplitModels laws R) : SplitModels laws S :=
  ⟨presented S A.obj (Split.keeps S A.property.1).2, Split.presented S A.property.1,
    presented_laws laws R S ⟨A.obj, A.property.2⟩ (Split.keeps S A.property.1).2⟩

/-- The corresponding component for equations with split inclusions. -/
private def splitLawAt (A : SplitModels laws R) :
    (splitLawChange laws R S).obj A ≅ presentedSplitModel laws R S A :=
  ObjectProperty.isoMk _ (quotientIso S A.obj (Split.keeps S A.property.1).2).symm

/-- Extend a split Law model over an arbitrary coefficient map by generators. -/
def presentedSplitLaw : SplitModels laws R ⥤ SplitModels laws S :=
  (splitLawChange laws R S).copyObj (presentedSplitModel laws R S) (splitLawAt laws R S)

/-- The comparison as an isomorphism of functors between split Law categories. -/
def splitLawNative : presentedSplitLaw laws R S ≅ splitLawChange laws R S :=
  ((splitLawChange laws R S).isoCopyObj (presentedSplitModel laws R S) (splitLawAt laws R S)).symm

/-- The presentation comparison also preserves every graph map of split Law models. -/
def splitLawComparison :
    ReadingTransport.transport (splitLawIso laws R) (splitLawIso laws S)
      (presentedSplitLaw laws R S) ≅ splitLawTables laws R S :=
  ReadingTransport.cell (splitLawIso laws R) (splitLawIso laws S)
    (splitLawNative laws R S)

end Extension

namespace SpecifiedTables

open SemanticChanges.TensorTheory

variable {k : Type u} [CommRing k] (P : Specified.Presentation k)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S)

/-- The quotient gives a model of the actual specified theory of Chapter 7. -/
def quotientModel (A : Specified.Models P R) : Specified.Models P S := by
  letI := f.hom.toRingHom.toAlgebra
  refine ⟨Extension.presented S A.obj (fun p => A.property.1 p S),
    Extension.presented_admits S A.obj A.property.1, fun l => ?_⟩
  exact (RealizationFamilies.TensorLaw.holds_iff_of_iso _
    (PresentedExtension.structureIso S A.obj.toTensorStructure)).mpr
      (((Specified.coefficientChange P f).obj A).property.2 l)

/-- Identify the quotient at a model with its native scalar extension including
every relation and partial value. -/
def quotientAt (A : Specified.Models P R) :
    quotientModel P f A ≅ (Specified.coefficientChange P f).obj A := by
  letI := f.hom.toRingHom.toAlgebra
  exact ObjectProperty.isoMk _ (Extension.quotientIso S A.obj (fun p => A.property.1 p S) ≪≫
    eqToIso (change_obj P f A))

/-- The generator extension on every morphism of specified models. -/
def quotientChange : Specified.Models P R ⥤ Specified.Models P S :=
  (Specified.coefficientChange P f).copyObj (quotientModel P f) (fun A => (quotientAt P f A).symm)

/-- Project both directions of the comparison on admitted objects before
substituting the dependent diagrams and the scalar-extension functor. -/
private theorem lift_components {C : Type*} [Category C] {Q : ObjectProperty C}
    {A B : Q.FullSubcategory} {U : C} (e : A.obj ≅ U) (i : U = B.obj) :
    let t := Q.isoMk (X := A) (Y := B) (e ≪≫ eqToIso i)
    t.hom.hom = e.hom ≫ eqToHom i ∧ t.inv.hom = eqToHom i.symm ≫ e.inv :=
  ⟨rfl, rfl⟩

/-- The map on a specified model is the previously constructed diagram map on
generators, without any change to the original carrier comparisons. -/
theorem quotientChange_map {A B : Specified.Models P R} (g : A ⟶ B) :
    letI := f.hom.toRingHom.toAlgebra
    ((quotientChange P f).map g).hom =
      Extension.presentedMap S (fun p => A.property.1 p S) (fun p => B.property.1 p S) g.hom := by
  letI := f.hom.toRingHom.toAlgebra
  let a : Extension.Allows S A.obj := fun p => A.property.1 p S
  let b : Extension.Allows S B.obj := fun p => B.property.1 p S
  let u := (Extension.quotientIso S A.obj a).hom
  let v := (Extension.quotientIso S B.obj b).inv
  have e := (conj_eqToHom_iff_heq (Extension.changeMap S a b g.hom)
    ((Specified.coefficientChange P f).map g).hom (change_obj P f A) (change_obj P f B)).mpr
      (change_map P f g)
  have qA : (quotientAt P f A).hom.hom = u ≫ eqToHom (change_obj P f A) :=
    (lift_components (A := quotientModel P f A) (B := (Specified.coefficientChange P f).obj A)
      (Extension.quotientIso S A.obj a) (change_obj P f A)).1
  have qB : (quotientAt P f B).inv.hom = eqToHom (change_obj P f B).symm ≫ v :=
    (lift_components (A := quotientModel P f B) (B := (Specified.coefficientChange P f).obj B)
      (Extension.quotientIso S B.obj b) (change_obj P f B)).2
  have q : ((quotientChange P f).map g).hom = (quotientAt P f A).hom.hom ≫
      ((Specified.coefficientChange P f).map g).hom ≫ (quotientAt P f B).inv.hom := rfl
  rw [q, qA, qB, Extension.presentedMap_eq, e]
  simp only [Category.assoc, u, v]

/-- The functor comparing the actual Chapter 7 scalar extension and the quotient. -/
def quotientNative : quotientChange P f ≅ Specified.coefficientChange P f :=
  ((Specified.coefficientChange P f).isoCopyObj (quotientModel P f)
    (fun A => (quotientAt P f A).symm)).symm

/-- The local quotient functor is naturally isomorphic to the specified change. -/
def quotientComparison :
    ReadingTransport.transport (modelIso P R) (modelIso P S) (quotientChange P f) ≅ change P f :=
  ReadingTransport.cell (modelIso P R) (modelIso P S) (quotientNative P f)

end SpecifiedTables

end SHIGURE.Reconstruction.TensorDomains
