import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainPresentation
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainTransport
import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphChange

/-! # The natural comparison from formal generators to scalar tensors

## Implementation notes

For Theorem 22.2a(1) the quotient construction must also recover the
action of an arbitrary comparison on generator classes. First use the
isomorphism of the complete diagrams and `Functor.copyObj` to transport
each map, and then identify it on generators. This obtains functorial maps even for
noninjective carrier graphs. Choosing domain preimages independently
of that isomorphism would demand additional independence proofs.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.Extension

open CategoryTheory TensorRealization TensorDomainStructure

section Components

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  {σ : Signature.{u}} {A B : Diagrams R σ}

/-- The actual arrow on presentations, with both the domain and partial-value squares. -/
def presentedMap (a : Allows S A) (b : Allows S B) (f : A ⟶ B) :
    presented S A a ⟶ presented S B b :=
  (quotientIso S A a).hom ≫ changeMap S a b f ≫ (quotientIso S B b).inv

/-- The presentation square identifies each comparison with the transported
linear map, including the proofs for every relation and partial operation. -/
theorem presentedMap_eq (a : Allows S A) (b : Allows S B) (f : A ⟶ B) :
    presentedMap S a b f = (quotientIso S A a).hom ≫ changeMap S a b f ≫
      (quotientIso S B b).inv := rfl

/-- The linear maps just constructed agree with those independently induced by
the graph maps on all generators modulo the three module relations. -/
theorem presentedMap_sort (a : Allows S A) (b : Allows S B) (f : A ⟶ B) (s : σ.SortType) :
    ((presentedMap S a b f).val s).hom = PresentedExtension.map S (f.val s).hom :=
  PresentedExtension.change_map S (forgetHom f) s

/-- A generator class is carried to the generator of its original image. -/
theorem presentedMap_point (a : Allows S A) (b : Allows S B) (f : A ⟶ B)
    (s : σ.SortType) (x : A.carrier s) :
    ((presentedMap S a b f).val s).hom (PresentedExtension.point R S (A.carrier s) x) =
      PresentedExtension.point R S (B.carrier s) ((f.val s).hom x) := by
  rw [presentedMap_sort]
  exact PresentedExtension.map_point S (f.val s).hom x

/-- Every declared inclusion still splits in the generator presentation. -/
theorem Split.presented (h : Split A) :
    Split (Extension.presented S A (h.keeps S).2) :=
  ⟨fun r => (h.1 r).change S (presentedInput S A _),
    fun p => (h.2 p).change S (presentedInput S A _)⟩

end Components

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (σ : Signature.{u})

/-- The extension of every diagram by formal generators at a flat coefficient map. -/
def presentedFlat [Module.Flat R S] : Diagrams R σ ⥤ Diagrams S σ :=
  (flatChange R S σ).copyObj (fun X => presented S X (flat S X).2)
    (fun X => (quotientIso S X (flat S X).2).symm)

/-- The corresponding flat change on local tables is naturally isomorphic to tensoring. -/
def flatComparison [Module.Flat R S] :
    ReadingTransport.transport (Object.categoryIso R σ) (Object.categoryIso S σ)
      (presentedFlat R S σ) ≅ flatTables R S σ :=
  ReadingTransport.cell (Object.categoryIso R σ) (Object.categoryIso S σ)
    ((flatChange R S σ).isoCopyObj (fun X => presented S X (flat S X).2)
      (fun X => (quotientIso S X (flat S X).2).symm)).symm

/-- The changed presentation as an object of the full split subcategory. -/
private def splitObject (X : SplitDiagrams R σ) : SplitDiagrams S σ :=
  ⟨presented S X.obj (Split.keeps S X.property).2, Split.presented S X.property⟩

/-- The tensor comparison at a split object, directed toward the generator presentation. -/
private def splitAt (X : SplitDiagrams R σ) :
    (splitChange R S σ).obj X ≅ splitObject R S σ X :=
  ObjectProperty.isoMk _ (quotientIso S X.obj (Split.keeps S X.property).2).symm

/-- The split case of the presentation, at an arbitrary coefficient map. -/
def presentedSplit : SplitDiagrams R σ ⥤ SplitDiagrams S σ :=
  (splitChange R S σ).copyObj (splitObject R S σ) (splitAt R S σ)

/-- The generator comparison as a natural isomorphism of split diagram functors. -/
def splitNative : presentedSplit R S σ ≅ splitChange R S σ :=
  ((splitChange R S σ).isoCopyObj (splitObject R S σ) (splitAt R S σ)).symm

/-- Here too the comparison is natural on every map of the split tables. -/
def splitComparison :
    ReadingTransport.transport (splitIso R σ) (splitIso S σ) (presentedSplit R S σ) ≅
      splitTables R S σ :=
  ReadingTransport.cell (splitIso R σ) (splitIso S σ) (splitNative R S σ)

/-- The maps of the flat presentation act by the explicit graph formula. -/
theorem presentedFlat_map [Module.Flat R S] {X Y : Diagrams R σ} (f : X ⟶ Y) :
    (presentedFlat R S σ).map f = presentedMap S (flat S X).2 (flat S Y).2 f := rfl

/-- Forgetting the property of splitting leaves precisely the same graph formula. -/
theorem presentedSplit_map {X Y : SplitDiagrams R σ} (f : X ⟶ Y) :
    ((presentedSplit R S σ).map f).hom =
      presentedMap S (Split.keeps S X.property).2 (Split.keeps S Y.property).2 f.hom := rfl

end SHIGURE.Reconstruction.TensorDomains.Extension
