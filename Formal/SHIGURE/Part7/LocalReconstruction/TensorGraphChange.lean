import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphExtension
import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphModels
import Formal.SHIGURE.Part2.Families.SchemeLawLocality

/-! # Scalar change for tensor tables and written Laws (Theorem 22.2a)

## Implementation notes

We first extend every carrier and every operation on the generator
quotient. A comparison acts on classes by its original graph, so a
quotient map may have a kernel. Transporting the structured maps along
the tensor isomorphisms supplies the preservation equations even for
nonflat maps. The equations on generators identify these maps with
the independent construction on modules. Restriction to the Law
subcategory uses invariance of tensor evaluation under isomorphisms.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.PresentedExtension

open CategoryTheory TensorRealization

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
    {σ : Signature.{u}}

/-- Change coefficients on all modules, operations, quantities and comparisons. -/
def structureChange (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (σ : Signature.{u}) :
    TensorStructure R σ ⥤ TensorStructure S σ where
  obj A := structureOver S A
  map {A B} f := (structureIso S A).hom ≫
    (extendStructureFunctor R S σ).map f ≫ (structureIso S B).inv
  map_id A := by
    rw [CategoryTheory.Functor.map_id]
    exact (congrArg ((structureIso S A).hom ≫ ·)
      (Category.id_comp (structureIso S A).inv)).trans (structureIso S A).hom_inv_id
  map_comp {A B C} f g := by
    simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]

/-- The comparison is natural in arbitrary structure maps. -/
def structureChangeIso (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (σ : Signature.{u}) :
    structureChange R S σ ≅ extendStructureFunctor R S σ :=
  NatIso.ofComponents (structureIso S) (by
    intro A B f
    change ((structureIso S A).hom ≫ (extendStructureFunctor R S σ).map f ≫
      (structureIso S B).inv) ≫ (structureIso S B).hom = _
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- On each sort this is the actual linear extension from the graph generators. -/
theorem change_map {A B : TensorStructure R σ} (f : A ⟶ B) (s : σ.SortType) :
    ((structureChange R S σ).map f).onSort s = map S (f.onSort s) := by
  apply LinearMap.ext
  intro x
  apply (tensorEquiv R S (B.carrier s)).injective
  have h := LinearMap.congr_fun (natural S (f.onSort s)) x
  change tensorEquiv R S (B.carrier s) ((tensorEquiv R S (B.carrier s)).symm
    ((f.onSort s).baseChange S (tensorEquiv R S (A.carrier s) x))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact h.symm

/-- Every original graph entry reappears on its generator after changing scalars. -/
theorem change_map_point {A B : TensorStructure R σ} (f : A ⟶ B) (s : σ.SortType)
    (x : A.carrier s) :
    ((structureChange R S σ).map f).onSort s (point R S (A.carrier s) x) =
      point R S (B.carrier s) (f.onSort s x) := by
  rw [change_map]
  exact map_point S (f.onSort s) x

open SemanticChanges.TensorTheory

variable {k : Type u} [CommRing k] (P : Presentation k)
    {A B : CommAlgCat.{u} k} (f : A ⟶ B)

/-- The independent quotient presentation satisfies the changed equations. -/
theorem changed_laws (X : Models P A) :
    letI := f.hom.toRingHom.toAlgebra
    modelsProperty P B (structureOver B X.obj) := by
  letI := f.hom.toRingHom.toAlgebra
  intro l
  exact (RealizationFamilies.TensorLaw.holds_iff_of_iso
    ((P.law l).mapScalars (algebraMap k B)) (structureIso B X.obj)).mpr
      (((coefficientChange P f).obj X).property l)

/-- Scalar extension inside the model category, with the quotient carriers. -/
def modelChange : Models P A ⥤ Models P B := by
  letI := f.hom.toRingHom.toAlgebra
  exact (modelsProperty P B).lift
    ((modelsProperty P A).ι ⋙ structureChange A B P.signature) (changed_laws P f)

/-- Comparison to the coefficient functor of Chapter 7 on the entire model category. -/
def modelChangeIso : modelChange P f ≅ coefficientChange P f := by
  letI := f.hom.toRingHom.toAlgebra
  exact NatIso.ofComponents
    (fun X => (modelsProperty P B).isoMk (structureIso B X.obj)) (by
      intro X Y h
      exact ObjectProperty.hom_ext _ ((structureChangeIso A B P.signature).hom.naturality h.hom))

end SHIGURE.Reconstruction.PresentedExtension
