import Formal.SHIGURE.Part7.LocalReconstruction.ReadingFunctor
import Formal.SHIGURE.Part7.LocalReconstruction.SheafLogic
import Formal.SHIGURE.Part7.LocalReconstruction.SheafStructureMaps
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! # The category equivalence for sheaf tables (Theorem 22.2a)

## Implementation notes

The explicit inverses on objects and on each Hom give inverse functors.
We first allow every signature. An independent table predicate, once shown
equivalent to the semantic one under assembly, then cuts out the desired
full subcategory. This applies to the Laws of an arbitrary theory and
later to simultaneous local splitting.
-/

namespace SHIGURE.Reconstruction.SheafTables.Diagram

open CategoryTheory

universe u v w

noncomputable section

variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C} {σ : Signature.{u}}

/-- Theorem 22.2a for the complete category of primitive sheaf structures.
The inverse to reading is assembly on every graph. -/
def iso (σ : Signature.{u}) (J : GrothendieckTopology C) :
    Cat.of (SheafStructure σ J) ≅ Cat.of (Diagram σ J) :=
  ReadingFunctor.iso (fullyFaithful σ J) read assemble_read read_assemble

/-- The reading functor, including its action on noninvertible comparisons. -/
abbrev reading (σ : Signature.{u}) (J : GrothendieckTopology C) :
    SheafStructure σ J ⥤ Diagram σ J :=
  (iso σ J).hom.toFunctor

/-- Reading an arbitrary structure uses the original finite tables. -/
theorem reading_obj (M : SheafStructure σ J) : (reading σ J).obj M = read M := rfl

/-- The arrow round trip has the precise transports determined by the
strictly recovered endpoint structures. -/
theorem assembly_reading_map {M N : SheafStructure σ J} (f : M ⟶ N) :
    (assembly σ J).map ((reading σ J).map f) =
      eqToHom (assemble_read M) ≫ f ≫ eqToHom (assemble_read N).symm :=
  ReadingFunctor.map (fullyFaithful σ J) read assemble_read f

/-- The composite on all sheaves and their primitive maps is the identity. -/
theorem reading_assembly (σ : Signature.{u}) (J : GrothendieckTopology C) :
    reading σ J ⋙ assembly σ J = 𝟭 _ :=
  ReadingFunctor.reading_assembly (fullyFaithful σ J) read assemble_read

/-- The reverse composite is the identity on the entire graph category. -/
theorem assembly_reading (σ : Signature.{u}) (J : GrothendieckTopology C) :
    assembly σ J ⋙ reading σ J = 𝟭 _ :=
  ReadingFunctor.assembly_reading (fullyFaithful σ J) read assemble_read read_assemble

section Property

variable (P : ObjectProperty (Diagram σ J)) (Q : ObjectProperty (SheafStructure σ J))
  (h : ∀ A, P A ↔ Q A.assemble)

/-- Restrict assembly using a condition proved equivalent on the two presentations. -/
def restricted (h : ∀ A, P A ↔ Q A.assemble) : P.FullSubcategory ⥤ Q.FullSubcategory where
  obj A := ⟨A.obj.assemble, (h A.obj).mp A.property⟩
  map d := ObjectProperty.homMk (assembleHom d.hom)
  map_id _ := ObjectProperty.hom_ext _ (assembleHom_readHom _)
  map_comp _ _ := ObjectProperty.hom_ext _ (assembleHom_readHom _)

/-- Restricting the objects leaves all Hom bijections intact. -/
def restrictedFullyFaithful : (restricted P Q h).FullyFaithful where
  preimage f := ObjectProperty.homMk (readHom f.hom)
  map_preimage f := ObjectProperty.hom_ext _ (assembleHom_readHom f.hom)
  preimage_map d := ObjectProperty.hom_ext _ (readHom_assembleHom d.hom)

/-- Read the original tables on every permitted semantic object. -/
def restrictedRead (h : ∀ A, P A ↔ Q A.assemble) (M : Q.FullSubcategory) :
    P.FullSubcategory :=
  ⟨read M.obj, (h _).mpr (by rw [assemble_read]; exact M.property)⟩

/-- Theorem 22.2a on any full subcategory specified by equivalent conditions. -/
def restrictedIso (h : ∀ A, P A ↔ Q A.assemble) :
    Cat.of Q.FullSubcategory ≅ Cat.of P.FullSubcategory :=
  ReadingFunctor.iso (restrictedFullyFaithful P Q h) (restrictedRead P Q h)
    (fun M => ObjectProperty.FullSubcategory.ext (assemble_read M.obj))
    (fun A => ObjectProperty.FullSubcategory.ext (read_assemble A.obj))

end Property

/-- Local Laws tested at each context and each test object. -/
def laws (T : Theory.{u}) (J : GrothendieckTopology C) :
    ObjectProperty (Diagram T.signature J) :=
  fun A => ∀ n : T.LawName, A.holds (T.law n)

/-- The corresponding Law subcategory for the sheaf semantics of Definition 4.1. -/
def semanticLaws (T : Theory.{u}) (J : GrothendieckTopology C) :
    ObjectProperty (SheafStructure T.signature J) :=
  fun M => ∀ n : T.LawName, M.holdsLaw (T.law n)

/-- Both implications for all the named Laws, without a finiteness assumption. -/
theorem laws_iff (T : Theory.{u}) (A : Diagram T.signature J) :
    laws T J A ↔ semanticLaws T J A.assemble :=
  forall_congr' fun n => A.holds_iff (T.law n)

/-- Theorem 22.2a. Reading and assembly give an isomorphism on sheaf models
of an arbitrary theory, including all comparisons. -/
def modelIso (T : Theory.{u}) (J : GrothendieckTopology C) :
    Cat.of (semanticLaws T J).FullSubcategory ≅ Cat.of (laws T J).FullSubcategory :=
  restrictedIso _ _ (laws_iff T)

end

end SHIGURE.Reconstruction.SheafTables.Diagram
