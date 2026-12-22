import Formal.SHIGURE.Part7.LocalReconstruction.GeometryLocalSigned
import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySignedActions

/-! # Retaining actual action queries in the local category (Example 22.2b)

## Implementation notes

For the signed explicit comparison the action entries may be required
in the local input. Since their admissible values were proved unique,
deleting them induces an isomorphism of local categories. We carry out
the change of format with a common object table and then identify its
actual comparison map with the first projection on the extended tables.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

open CategoryTheory

namespace TablePresentation

variable {C : Type u} [Category.{v} C] (P : TablePresentation C)
  (R : ∀ X Y : C, Rows.{v,v} (X ⟶ Y))

/-- Replace only the comparison rows, keeping the complete object table. -/
def usingRows : TablePresentation C := ⟨P.objects, R⟩

/-- Decode each comparison in the first format and encode it in the second. -/
def translate : P.Object ⥤ (P.usingRows R).Object where
  obj X := ⟨X.tables⟩
  map {X Y} a := (R (P.realize X) (P.realize Y)).assemble.symm
    ((P.comparisons X Y).assemble a)
  map_id X := congrArg (R (P.realize X) (P.realize X)).assemble.symm
    ((P.comparisons X X).assemble.apply_symm_apply (𝟙 (P.realize X)))
  map_comp {X Y Z} a b := by
    change (R _ _).assemble.symm ((P.comparisons X Z).assemble
        ((P.comparisons X Z).assemble.symm
        ((P.comparisons X Y).assemble a ≫ (P.comparisons Y Z).assemble b))) =
      (R _ _).assemble.symm
        ((R _ _).assemble ((R (P.realize X) (P.realize Y)).assemble.symm
          ((P.comparisons X Y).assemble a)) ≫
         (R _ _).assemble ((R (P.realize Y) (P.realize Z)).assemble.symm
          ((P.comparisons Y Z).assemble b)))
    simp only [Equiv.apply_symm_apply]

/-- Translation of a local comparison is the composite of the two readings. -/
theorem translate_map {X Y : P.Object} (f : X ⟶ Y) :
    (P.translate R).map f = (R (P.realize X) (P.realize Y)).assemble.symm
      ((P.comparisons X Y).assemble f) := rfl

/-- The translation is bijective on every pair of local Hom sets. -/
def translateFullyFaithful : (P.translate R).FullyFaithful where
  preimage {X Y} a := (P.comparisons X Y).assemble.symm
    ((R (P.realize X) (P.realize Y)).assemble a)
  map_preimage {X Y} a := by
    let e := (P.comparisons X Y).assemble
    let d := (R (P.realize X) (P.realize Y)).assemble
    exact (e.trans d.symm).apply_symm_apply a
  preimage_map {X Y} a := by
    let e := (P.comparisons X Y).assemble
    let d := (R (P.realize X) (P.realize Y)).assemble
    exact (e.trans d.symm).symm_apply_apply a

/-- The same object table in both directions, with the specified translation as inverse. -/
def translateIso : Cat.of (P.usingRows R).Object ≅ Cat.of P.Object :=
  ReadingFunctor.iso (P.translateFullyFaithful R) (fun X => ⟨X.tables⟩)
    (fun _ => rfl) (fun _ => rfl)

/-- Translation is invisible to assembly, on objects and comparisons. -/
theorem translate_assembly :
    (P.translateIso R).inv.toFunctor ⋙ (P.usingRows R).assembly = P.assembly := by
  refine CategoryTheory.Functor.ext (F := P.translate R ⋙ (P.usingRows R).assembly)
    (G := P.assembly) (fun _ => rfl) ?_
  intro X Y f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (R (P.realize X) (P.realize Y)).assemble.apply_symm_apply
    ((P.comparisons X Y).assemble f)

end TablePresentation

namespace SignedRecord

variable {glue diagrams : Bool} {L : Type u}

/-- The extended local category still contains precisely the independent
refined object tables. -/
def actionPresentation (glue diagrams : Bool) (L : Type u) :
    TablePresentation (SignedRecord.{u,v} .explicit glue diagrams L) :=
  ⟨rows .explicit glue diagrams L, actions⟩

/-- Reading all action queries recovers the complete native category. -/
def actionIso (glue diagrams : Bool) (L : Type u) :
    Cat.of (SignedRecord.{u,v} .explicit glue diagrams L) ≅
      Cat.of (actionPresentation.{u,v} glue diagrams L).Object :=
  (actionPresentation glue diagrams L).iso

/-- The two local categories differ only by the extra graph entries. -/
def formats (glue diagrams : Bool) (L : Type u) :
    Cat.of (LocalSigned.{u,v} .explicit glue diagrams L) ≅
      Cat.of (actionPresentation.{u,v} glue diagrams L).Object :=
  (actionPresentation glue diagrams L).translateIso comparisons

/-- The translation from extended to ordinary comparison rows is literally
the deletion of the last block. -/
theorem forget_actions {X Y : SignedRecord.{u,v} .explicit glue diagrams L}
    (t : (actions X Y).Data) :
    (comparisons X Y).assemble.symm ((actions X Y).assemble t) = t.1 :=
  (comparisons X Y).assemble.symm_apply_apply t.1

end SignedRecord

end SHIGURE.Reconstruction.Geometry
