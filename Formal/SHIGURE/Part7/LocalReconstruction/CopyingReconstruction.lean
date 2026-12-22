import Formal.SHIGURE.Part7.LocalReconstruction.SheafReconstruction
import Formal.SHIGURE.Part2.Recovery.CopyingBaseChange

/-! # Simultaneous local splitting of sheaf tables (Theorem 22.2a)

## Implementation notes

One open cover must work for the entire diagram, with one native model
per piece and one isomorphism respecting every declaration there. We
state this condition on the restricted tables. It is a proposition, so
neither the cover, nor the native presentations, nor the identifications
are part of a local object. Morphisms form a full subcategory and have
no splitting requirement.
-/

namespace SHIGURE.Reconstruction.CopyingTables

open CategoryTheory AlgebraicGeometry Opposite SHIGURE.Copying SheafTables

universe u

noncomputable section

variable {X Y : Scheme.{u}} {σ : Signature.{u}}

/-- All tables on the relative Zariski site, before imposing any splitting. -/
abbrev TablesOn (σ : Signature.{u}) (X : Scheme.{u}) :=
  Diagram σ (Scheme.zariskiTopology.over X)

/-- Pull back the primitive tables by restricting to the tests over the new scheme. -/
def restrict (g : Y ⟶ X) (A : TablesOn σ X) : TablesOn σ Y :=
  Diagram.read (restrictStructure g A.assemble)

/-- Assembly converts a table restriction into the original scheme restriction. -/
theorem assemble_restrict (g : Y ⟶ X) (A : TablesOn σ X) :
    (restrict g A).assemble = restrictStructure g A.assemble :=
  Diagram.assemble_read _

/-- The tables of a constant realization, including all primitive predicates and values. -/
def constant (X : Scheme.{u}) (A : Structure σ) : TablesOn σ X :=
  Diagram.read (constantStructure X A)

/-- Compare two semantic structures exactly by isomorphism of their tables. -/
theorem read_iso_iff (A B : SheafStructure σ (Scheme.zariskiTopology.over X)) :
    Nonempty (Diagram.read A ≅ Diagram.read B) ↔ Nonempty (A ≅ B) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨(eqToIso (Diagram.assemble_read A)).symm ≪≫
      (Diagram.assembly _ _).mapIso e ≪≫ eqToIso (Diagram.assemble_read B)⟩
  · rintro ⟨e⟩
    exact ⟨(Diagram.reading _ _).mapIso e⟩

/-- Simultaneous local splitting is a property. The quantifier over all the
declarations in a structure is inside a single comparison on each piece. -/
def Simultaneous (T : Theory.{u}) (A : TablesOn T.signature X) : Prop :=
  ∃ cover : Scheme.OpenCover.{u, u} X, ∀ i : cover.I₀, ∃ M : Model T,
    Nonempty (restrict (cover.f i) A ≅ constant (cover.X i) M.obj)

/-- Theorem 22.2a. The table condition is exactly the splitting condition of Definition 4.1. -/
theorem simultaneous_iff (T : Theory.{u}) (A : TablesOn T.signature X) :
    Simultaneous T A ↔ IsZariskiSplit T A.assemble :=
  exists_congr fun C => forall_congr' fun i => exists_congr fun M =>
    read_iso_iff (restrictStructure (C.f i) A.assemble) (constantStructure (C.X i) M.obj)

/-- Actual isomorphism of entire semantic structures preserves simultaneous splitting. -/
theorem split_of_iso (T : Theory.{u}) {A B : SheafStructure T.signature (Scheme.zariskiTopology.over X)}
    (e : A ≅ B) (h : IsZariskiSplit T A) : IsZariskiSplit T B := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun i => ?_⟩
  obtain ⟨M, ⟨d⟩⟩ := hC i
  exact ⟨M, ⟨(restrictStructureFunctor _ (C.f i)).mapIso e.symm ≪≫ d⟩⟩

/-- Both local conditions are tested on the tables, before forming the full subcategory. -/
def property (T : Theory.{u}) (X : Scheme.{u}) : ObjectProperty (TablesOn T.signature X) :=
  fun A => Simultaneous T A ∧ Diagram.laws T _ A

/-- The local category has all comparison graphs between the permitted objects. -/
abbrev Models (T : Theory.{u}) (X : Scheme.{u}) := (property T X).FullSubcategory

/-- Recovery of both the simultaneous splittings and all Laws. -/
theorem property_iff (T : Theory.{u}) (A : TablesOn T.signature X) :
    property T X A ↔ zariskiCopyingProperty T X A.assemble :=
  and_congr (simultaneous_iff T A) (Diagram.laws_iff T A)

/-- Theorem 22.2a. The locally split copying categories are isomorphic over
the full relative site, on objects and every comparison. -/
def iso (T : Theory.{u}) (X : Scheme.{u}) :
    Cat.of (zariskiCopyingProperty T X).FullSubcategory ≅ Cat.of (Models T X) :=
  Diagram.restrictedIso _ _ (property_iff T)

/-- The explicit reading of the original locally split sheaf models. -/
abbrev reading (T : Theory.{u}) (X : Scheme.{u}) := (iso T X).hom.toFunctor

/-- The inverse takes all the finite graph outputs and all the restricted predicates. -/
abbrev assembly (T : Theory.{u}) (X : Scheme.{u}) := (iso T X).inv.toFunctor

/-- Assembly on a model retains every primitive entry. -/
theorem assembly_obj (T : Theory.{u}) (A : Models T X) :
    ((assembly T X).obj A).obj = A.obj.assemble := rfl

/-- Reading on a model tests its whole underlying sheaf structure. -/
theorem reading_obj (T : Theory.{u}) (M : (zariskiCopyingProperty T X).FullSubcategory) :
    ((reading T X).obj M).obj = Diagram.read M.obj := rfl

/-- Assembly retains the full natural sheaf morphism represented by each graph. -/
theorem assembly_map {T : Theory.{u}} {A B : Models T X} (d : A ⟶ B) :
    ((assembly T X).map d).hom = Diagram.assembleHom d.hom := rfl

/-- The equivalence also lands in the actual coefficient model category of Part II. -/
def modeEquivalence {base : CoefficientRing.{u}} (T : Theory.{u}) (R : CoefficientAlgebra base) :
    (copyingMode base T).Models R ≌ Models T R.scalars.spec :=
  (copyingModeModelEquivalence T R).trans (Cat.equivOfIso (iso T R.scalars.spec))

/-- The product ring example gives an assembled object without any global
native identification, even though its sheets split simultaneously on a cover. -/
theorem local_only (k : Type u) [CommRing k] [Nontrivial k] :
    ∃ T : Theory.{u}, ∃ A : Models T (productSpectrum k),
      Simultaneous T A.obj ∧ ¬ ∃ N : Structure T.signature, Nonempty (constant _ N ≅ A.obj) := by
  obtain ⟨T, M, _, hM⟩ := SheafExamples.simultaneous_local_only k
  refine ⟨T, (reading T _).obj M, ((reading T _).obj M).property.1, ?_⟩
  rintro ⟨N, e⟩
  exact hM ⟨N, (read_iso_iff (constantStructure _ N) M.obj).mp e⟩

end

end SHIGURE.Reconstruction.CopyingTables
