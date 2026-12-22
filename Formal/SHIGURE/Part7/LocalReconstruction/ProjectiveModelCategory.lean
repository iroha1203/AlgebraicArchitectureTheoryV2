import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveModelMaps
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialCarrierTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTheoryFamily
import Formal.SHIGURE.Part2.Families.AffineSchemeComparison

/-! # Reconstruction of the entire affine locally free model category

## Implementation notes

Present an arbitrary locally free sheaf over the spectrum by its module,
using quasi-coherence. Retain each independent graph of the module and
read all primitive graphs on the algebras of the base. The actual sheaf
comparison identifies the assembled polynomial operations on each of the
original carriers. Its naturality supplies the reading functor without
any assumption that a proposed local model was in the image of reading.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests.ModelTable

open AlgebraicGeometry CategoryTheory PolynomialRealizations ModuleGraphs SchemeDescent

noncomputable section

variable {R : Type u} [CommRing R] {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- A temporary module presentation with actual identifications at every sort. -/
structure Presentation (A : LocallyFreePolynomialModels (Spec (.of R)) T) where
  /-- Base-module tables read on the coefficient carriers. -/
  modules : T.signature.SortType → Local.{u,u} R
  /-- Actual identifications with the associated sheaves of those carriers. -/
  iso (s) : A.str.carrier s ≅ sheaf (modules s).assemble

namespace Presentation

variable {A : LocallyFreePolynomialModels (Spec (.of R)) T}

/-- Every original affine model has a presentation, using the actual affine module comparison. -/
def choose (A : LocallyFreePolynomialModels (Spec (.of R)) T) : Presentation A := by
  have p (s : T.signature.SortType) : (tilde.functor (.of R)).essImage (A.str.carrier s) :=
    RealizationFamilies.affineModule_tilde_essImage _ ((A.2.property.1 s).1.quasiCoherent
      ⟨⊤, isAffineOpen_top _⟩)
  let M := fun s => (p s).choose
  let e (s) : sheaf (M s) ≅ A.str.carrier s := (p s).choose_spec.some
  refine ⟨fun s => Local.read (M s), fun s => (e s).symm ≪≫ ?_⟩
  exact eqToIso (congrArg sheaf ((Local.equiv R).symm_apply_apply (M s)).symm)

variable (P : Presentation A)

/-- The specified ranks give the finite principal-open tests on every module table. -/
theorem rank (s : T.signature.SortType) : (P.modules s).HasRank (A.1 s) :=
  ((P.modules s).hasRank_iff _).mpr
    ((affineTilde_finiteLocallyFreeOfRank_iff (R := .of R) (P.modules s).assemble _).mp
      ((A.2.property.1 s).ofIso (P.iso s)))

/-- The associated sheaves in the chosen presentation. -/
abbrev family (s) := sheaf (P.modules s).assemble

/-- The structure in Part 3 with the same primitive operations expressed on these sheaves. -/
def represented : LocallyFreePolynomialModels (Spec (.of R)) T :=
  ⟨A.1, A.str.transport P.family P.iso, fun s => (A.2.property.1 s).ofIso (P.iso s),
    fun Y g l => Structure.law_holds_of_iso
      (A.str.transportTestStructureIso P.family P.iso Y g) (A.2.property.2 Y g l)⟩

/-- The carrier isomorphisms give an actual isomorphism of the original models. -/
def representedIso : A ≅ P.represented :=
  LocallyFreePolynomialModels.Hom.isoOfCarrierIso
    { onSort := fun s => (P.iso s).hom
      total_comm := fun Y g => (A.str.transportTestStructureMap P.family P.iso Y g).total_comm
      quantity_comm := fun Y g => (A.str.transportTestStructureMap P.family P.iso Y g).quantity_comm }
    P.iso (fun _ => rfl)

/-- Read a primitive at the given fixed carriers, independently of all other primitives. -/
def primitive (Γ : List T.signature.SortType) (s : T.signature.SortType) :
    Primitive (fun t => (P.modules t).assemble) Γ s ≃
      SheafNaturalMap (polynomialInputModule P.family Γ) (P.family s) :=
  (Primitive.tableEquiv P.modules A.1 P.rank Γ s).trans (SheafPolynomial.Graph.equiv _ _).symm

/-- Every original primitive is read on all scalar extensions of the specified base modules. -/
def data : Data R T.signature where
  rank := A.1
  modules := P.modules
  carrierRank := P.rank
  total f := (P.primitive _ _).symm (P.represented.str.total f)
  quantity q := (P.primitive _ _).symm (P.represented.str.quantity q)

/-- On fixed presented carriers the result recovers the entire original structure by equality. -/
theorem assemble_data : P.data.assemble = P.represented.str :=
  SheafPolynomialStructure.ext rfl
    (heq_of_eq (funext fun f =>
      (P.primitive _ _).apply_symm_apply (P.represented.str.total f)))
    (heq_of_eq (funext fun q =>
      (P.primitive _ _).apply_symm_apply (P.represented.str.quantity q)))

/-- Reading a Part 3 model over any chosen presentation proves all direct algebra-test Laws. -/
def read : ModelTable R T where
  data := P.data
  laws := by
    apply (P.data.laws_iff (T := T)).mpr
    rw [P.assemble_data]
    exact P.represented.2.property.2

/-- Assembly restores the rank labels, the represented structure and every Law. -/
theorem assemble_read : P.read.assemble = P.represented :=
  Sigma.ext rfl (heq_of_eq (Subtype.ext P.assemble_data))

/-- The actual sheaf maps identify the assembled model with the original sheaf model. -/
def recover : P.read.assemble ≅ A := eqToIso P.assemble_read ≪≫ P.representedIso.symm

end Presentation

variable (R T)

/-- Read each object on its module presentation and each map at the actual endpoints. -/
def reading : LocallyFreePolynomialModels (Spec (.of R)) T ⥤ ModelTable R T where
  obj A := (Presentation.choose A).read
  map {A B} H := (fullyFaithful R T).preimage
    ((Presentation.choose A).recover.hom ≫ H ≫ (Presentation.choose B).recover.inv)
  map_id A := by
    apply (fullyFaithful R T).map_injective
    rw [(fullyFaithful R T).map_preimage, CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id]
  map_comp {A B C} H K := by
    apply (fullyFaithful R T).map_injective
    rw [Functor.map_comp, (fullyFaithful R T).map_preimage, (fullyFaithful R T).map_preimage,
      (fullyFaithful R T).map_preimage]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The semantic comparison for each read arrow uses exactly the chosen object isomorphisms. -/
theorem reading_map {A B : LocallyFreePolynomialModels (Spec (.of R)) T} (H : A ⟶ B) :
    (assembly R T).map ((reading R T).map H) =
      (Presentation.choose A).recover.hom ≫ H ≫ (Presentation.choose B).recover.inv :=
  (fullyFaithful R T).map_preimage _

/-- The Part 3 model category is restored naturally on objects and all morphisms. -/
def readingAssembly : reading R T ⋙ assembly R T ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A => (Presentation.choose A).recover) (by
    intro A B H
    rw [Functor.comp_map, reading_map, Functor.id_map,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- Recover all original graph tables by the comparison of their assembled carriers. -/
def assemblyReading : assembly R T ⋙ reading R T ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A => (fullyFaithful R T).preimageIso
    ((readingAssembly R T).app ((assembly R T).obj A))) (by
      intro A B H
      apply (fullyFaithful R T).map_injective
      rw [Functor.map_comp, Functor.map_comp, Functor.FullyFaithful.preimageIso_hom,
        Functor.FullyFaithful.preimageIso_hom, (fullyFaithful R T).map_preimage,
        (fullyFaithful R T).map_preimage]
      exact (readingAssembly R T).hom.naturality ((assembly R T).map H))

/-- Theorem 22.2a(3). The algebra-test category is equivalent to all original locally
free models over the spectrum, including every comparison of different rank profiles. -/
def equivalence : LocallyFreePolynomialModels (Spec (.of R)) T ≌ ModelTable R T :=
  CategoryTheory.Equivalence.mk (reading R T) (assembly R T)
    (readingAssembly R T).symm (assemblyReading R T)

end

end SHIGURE.Reconstruction.ProjectiveTests.ModelTable
