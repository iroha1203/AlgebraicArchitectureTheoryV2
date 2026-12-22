import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainTransport

/-! # Scalar extension in the equation categories with tensor domains

## Implementation notes

For Theorem 22.2a(1), testing all written equations and testing whether
an inclusion splits can be done independently. Restrict them together
as full subcategories of the reconstructed diagrams, so the domain and
partial-value squares on arrows remain unchanged. Restriction to models
with chosen retractions would impose equations on arrows that are absent
from the statement.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.Extension

open CategoryTheory TensorRealization TensorDomainStructure

variable {k L : Type u} [CommRing k] {σ : Signature.{u}} (laws : L → TensorLaw k σ)
    (R : Type u) [CommRing R] [Algebra k R]

/-- Native equation models whose specified inclusions split. -/
abbrev SplitModels :=
  (show ObjectProperty (Diagrams R σ) from fun A => Split A ∧
    ∀ l, ((laws l).mapScalars (algebraMap k R)).holds A.toTensorStructure).FullSubcategory

/-- The two independent tests on local entries, retaining all graph comparisons. -/
abbrev SplitEquationTables :=
  (show ObjectProperty (Object R σ) from fun A =>
    localSplit R σ A ∧ Equations.conditions laws R A).FullSubcategory

/-- The full reconstruction of Theorem 22.2a(1) with both sets of tests imposed. -/
def splitLawIso : Cat.of (SplitModels laws R) ≅ Cat.of (SplitEquationTables laws R) :=
  ReadingFunctor.restrictIso (A := Object.assembly R σ)
    (P := fun A => localSplit R σ A ∧ Equations.conditions laws R A)
    (Q := fun A => Split A ∧
      ∀ l, ((laws l).mapScalars (algebraMap k R)).holds A.toTensorStructure)
    (fun A => and_congr (localSplit_iff A) (Equations.conditions_iff laws R A))
    Object.read Object.assemble_read (Object.fullyFaithful R σ) Object.read_assemble

variable (S : Type u) [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S]

/-- Scalar change on split equation models, for an arbitrary coefficient map. -/
def splitLawChange : SplitModels laws R ⥤ SplitModels laws S :=
  restrictChange R S (σ := σ)
    (fun A => Split A ∧
      ∀ l, ((laws l).mapScalars (algebraMap k R)).holds A.toTensorStructure)
    (fun A => Split A ∧
      ∀ l, ((laws l).mapScalars (algebraMap k S)).holds A.toTensorStructure)
    (fun _ h => (Split.keeps S h.1).2)
    (fun A h => ⟨Split.change S h.1, law_change R S laws ⟨A, h.2⟩ (Split.keeps S h.1).2⟩)

/-- The split equation category is stable under arbitrary scalar changes. -/
def splitLawTables : SplitEquationTables laws R ⥤ SplitEquationTables laws S :=
  ReadingTransport.transport (splitLawIso laws R) (splitLawIso laws S) (splitLawChange laws R S)

/-- The flat case makes no additional requirement on the equation models. -/
def flatLawTables [Module.Flat R S] : Equations.Models laws R ⥤ Equations.Models laws S :=
  ReadingTransport.transport (Equations.modelIso laws R) (Equations.modelIso laws S)
    (flatLawChange R S laws)

/-- Assembly and reading preserve split Law changes on both objects and maps. -/
theorem splitLaw_squares :
    (splitLawIso laws R).hom.toFunctor ⋙ splitLawTables laws R S =
      splitLawChange laws R S ⋙ (splitLawIso laws S).hom.toFunctor ∧
    splitLawTables laws R S ⋙ (splitLawIso laws S).inv.toFunctor =
      (splitLawIso laws R).inv.toFunctor ⋙ splitLawChange laws R S :=
  ⟨ReadingTransport.reading (splitLawIso laws R) (splitLawIso laws S) _,
    ReadingTransport.assembly (splitLawIso laws R) (splitLawIso laws S) _⟩

/-- Both reconstruction functors preserve the changed Law models at a flat map. -/
theorem flatLaw_squares [Module.Flat R S] :
    Equations.reading laws R ⋙ flatLawTables laws R S =
      flatLawChange R S laws ⋙ Equations.reading laws S ∧
    flatLawTables laws R S ⋙ Equations.assembly laws S =
      Equations.assembly laws R ⋙ flatLawChange R S laws :=
  ⟨ReadingTransport.reading (Equations.modelIso laws R) (Equations.modelIso laws S) _,
    ReadingTransport.assembly (Equations.modelIso laws R) (Equations.modelIso laws S) _⟩

/-- All diagrams of the split equation category have the same unit comparison. -/
def splitLawUnit : splitLawChange laws R R ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A => ObjectProperty.isoMk _ (unitIso A.obj))
    (fun f => ObjectProperty.hom_ext _ (unit_natural f.hom))

/-- The local unit comparison on split equation tables. -/
def splitLawTablesUnit : splitLawTables laws R R ≅ 𝟭 _ :=
  ReadingTransport.unit (splitLawIso laws R) (splitLawUnit laws R)

/-- The native comparison for the unit map on all equation models. -/
def flatLawUnit : flatLawChange R R laws ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A => ObjectProperty.isoMk _ (unitIso A.obj))
    (fun f => ObjectProperty.hom_ext _ (unit_natural f.hom))

/-- The local unit comparison on all equation tables. -/
def flatLawTablesUnit : flatLawTables laws R R ≅ 𝟭 _ :=
  ReadingTransport.unit (Equations.modelIso laws R) (flatLawUnit laws R)

/-- The unit and its inverse in the split equation category commute with both
reconstruction functors. -/
theorem splitLawUnit_squares :
    HEq (Functor.isoWhiskerLeft (splitLawIso laws R).hom.toFunctor (splitLawTablesUnit laws R))
      (Functor.isoWhiskerRight (splitLawUnit laws R) (splitLawIso laws R).hom.toFunctor) ∧
    HEq (Functor.isoWhiskerRight (splitLawTablesUnit laws R) (splitLawIso laws R).inv.toFunctor)
      (Functor.isoWhiskerLeft (splitLawIso laws R).inv.toFunctor (splitLawUnit laws R)) :=
  ⟨ReadingTransport.reading_compare (splitLawIso laws R) (splitLawIso laws R)
      (splitLawUnit laws R) rfl (ReadingTransport.transport_id (splitLawIso laws R)).symm,
    ReadingTransport.assembly_compare (splitLawIso laws R) (splitLawIso laws R)
      (splitLawUnit laws R) rfl (ReadingTransport.transport_id (splitLawIso laws R)).symm⟩

/-- Both reconstruction functors preserve the unit on arbitrary equation models. -/
theorem flatLawUnit_squares :
    HEq (Functor.isoWhiskerLeft (Equations.reading laws R) (flatLawTablesUnit laws R))
      (Functor.isoWhiskerRight (flatLawUnit laws R) (Equations.reading laws R)) ∧
    HEq (Functor.isoWhiskerRight (flatLawTablesUnit laws R) (Equations.assembly laws R))
      (Functor.isoWhiskerLeft (Equations.assembly laws R) (flatLawUnit laws R)) :=
  ⟨ReadingTransport.reading_compare (Equations.modelIso laws R) (Equations.modelIso laws R)
      (flatLawUnit laws R) rfl (ReadingTransport.transport_id (Equations.modelIso laws R)).symm,
    ReadingTransport.assembly_compare (Equations.modelIso laws R) (Equations.modelIso laws R)
      (flatLawUnit laws R) rfl (ReadingTransport.transport_id (Equations.modelIso laws R)).symm⟩

variable (T : Type u) [CommRing T] [Algebra k T] [Algebra R T] [Algebra S T]
  [IsScalarTower R S T] [IsScalarTower k R T] [IsScalarTower k S T]

/-- Successive extensions on the full category of split equation models. -/
def splitLawTower : splitLawChange laws R S ⋙ splitLawChange laws S T ≅ splitLawChange laws R T :=
  NatIso.ofComponents (fun A => ObjectProperty.isoMk _
    (towerIso S T (Split.keeps S A.property.1) (Split.keeps T A.property.1).2))
    (fun {A B} f => ObjectProperty.hom_ext _
      (tower_natural S T (Split.keeps S A.property.1) (Split.keeps T A.property.1).2
        (Split.keeps S B.property.1) (Split.keeps T B.property.1).2 f.hom))

/-- The induced comparison on all local split equation tables. -/
def splitLawTablesTower :
    splitLawTables laws R S ⋙ splitLawTables laws S T ≅ splitLawTables laws R T :=
  ReadingTransport.composition (splitLawIso laws R) (splitLawIso laws S) (splitLawIso laws T)
    (F := splitLawChange laws R S) (G := splitLawChange laws S T) (splitLawTower laws R S T)

/-- Both reconstruction functors commute with composition in split mode,
including both directions of the transformation. -/
theorem splitLawTower_squares :
    HEq (Functor.isoWhiskerLeft (splitLawIso laws R).hom.toFunctor (splitLawTablesTower laws R S T))
      (Functor.isoWhiskerRight (splitLawTower laws R S T) (splitLawIso laws T).hom.toFunctor) ∧
    HEq (Functor.isoWhiskerRight (splitLawTablesTower laws R S T) (splitLawIso laws T).inv.toFunctor)
      (Functor.isoWhiskerLeft (splitLawIso laws R).inv.toFunctor (splitLawTower laws R S T)) :=
  ⟨ReadingTransport.reading_composition (splitLawIso laws R) (splitLawIso laws S)
      (splitLawIso laws T) (F := splitLawChange laws R S) (G := splitLawChange laws S T)
      (splitLawTower laws R S T),
    ReadingTransport.assembly_composition (splitLawIso laws R) (splitLawIso laws S)
      (splitLawIso laws T) (F := splitLawChange laws R S) (G := splitLawChange laws S T)
      (splitLawTower laws R S T)⟩

variable [Module.Flat R S] [Module.Flat S T]

/-- For a pair of flat maps the composite is flat, and the tensor comparison
is an isomorphism in the native equation category. -/
def flatLawTower :
    letI := Module.Flat.trans R S T
    flatLawChange R S laws ⋙ flatLawChange S T laws ≅ flatLawChange R T laws := by
  letI := Module.Flat.trans R S T
  exact NatIso.ofComponents (fun A => ObjectProperty.isoMk _
    (towerIso S T (flat S A.obj) (flat T A.obj).2))
    (fun {A B} f => ObjectProperty.hom_ext _
      (tower_natural S T (flat S A.obj) (flat T A.obj).2 (flat S B.obj) (flat T B.obj).2 f.hom))

/-- The same isomorphism acts on the local equation tables. -/
def flatLawTablesTower :
    letI := Module.Flat.trans R S T
    flatLawTables laws R S ⋙ flatLawTables laws S T ≅ flatLawTables laws R T := by
  letI := Module.Flat.trans R S T
  exact ReadingTransport.composition (Equations.modelIso laws R) (Equations.modelIso laws S)
    (Equations.modelIso laws T) (F := flatLawChange R S laws) (G := flatLawChange S T laws)
    (flatLawTower laws R S T)

/-- Both reconstruction functors preserve the tower comparison in the
equation category over flat coefficient maps. -/
theorem flatLawTower_squares :
    HEq (Functor.isoWhiskerLeft (Equations.reading laws R) (flatLawTablesTower laws R S T))
      (Functor.isoWhiskerRight (flatLawTower laws R S T) (Equations.reading laws T)) ∧
    HEq (Functor.isoWhiskerRight (flatLawTablesTower laws R S T) (Equations.assembly laws T))
      (Functor.isoWhiskerLeft (Equations.assembly laws R) (flatLawTower laws R S T)) :=
  ⟨ReadingTransport.reading_composition (Equations.modelIso laws R) (Equations.modelIso laws S)
      (Equations.modelIso laws T) (F := flatLawChange R S laws) (G := flatLawChange S T laws)
      (flatLawTower laws R S T),
    ReadingTransport.assembly_composition (Equations.modelIso laws R) (Equations.modelIso laws S)
      (Equations.modelIso laws T) (F := flatLawChange R S laws) (G := flatLawChange S T laws)
      (flatLawTower laws R S T)⟩

end SHIGURE.Reconstruction.TensorDomains.Extension
