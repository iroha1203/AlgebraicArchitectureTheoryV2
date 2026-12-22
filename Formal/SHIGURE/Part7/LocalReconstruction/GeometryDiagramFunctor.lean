import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRefinedClasses
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryReflectionExamples

/-! # Local comparison with the named diagram test omitted (Example 22.2b)

## Implementation notes

On the same object data we may require preservation of every designated
cover diagram or just the pointwise requirements and overlaps. The second
category still remembers which diagrams are chosen on each object.
Its larger Hom sets are detected on the tables as well as on the quotient.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

open CategoryTheory

namespace TablePresentation

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
  (P : TablePresentation C) (Q : TablePresentation D) (F : C ⥤ D)

/-- Apply a comparison of the principal categories to their actual tables. -/
def transfer : P.Object ⥤ Q.Object := P.assembly ⋙ F ⋙ Q.iso.hom.toFunctor

/-- Transferring a comparison commutes with assembling the primitive data. -/
theorem transfer_assembly : P.transfer Q F ⋙ Q.assembly = P.assembly ⋙ F := by
  have h := congrArg Cat.Hom.toFunctor Q.iso.hom_inv_id
  change Q.iso.hom.toFunctor ⋙ Q.assembly = 𝟭 D at h
  unfold transfer
  rw [Functor.assoc, Functor.assoc, h]
  rfl

/-- Reading the comparison at either pair of endpoints gives the same functor. -/
theorem read_transfer : P.iso.hom.toFunctor ⋙ P.transfer Q F = F ⋙ Q.iso.hom.toFunctor := by
  have h := congrArg Cat.Hom.toFunctor P.iso.hom_inv_id
  change P.iso.hom.toFunctor ⋙ P.assembly = 𝟭 C at h
  unfold transfer
  rw [← Functor.assoc, h]
  exact Functor.id_comp _

/-- A missing principal comparison is still missing on tables. -/
theorem transfer_full_iff : (P.transfer Q F).Full ↔ F.Full := by
  constructor
  · intro h
    haveI : P.iso.hom.toFunctor.Full := (Cat.equivOfIso P.iso).full_functor
    haveI : Q.iso.hom.toFunctor.Faithful := (Cat.equivOfIso Q.iso).faithful_functor
    exact Functor.Full.of_comp_faithful_iso (eqToIso (P.read_transfer Q F).symm)
  · intro h
    haveI : P.assembly.Full := P.fullyFaithful.full
    haveI : Q.iso.hom.toFunctor.Full := (Cat.equivOfIso Q.iso).full_functor
    unfold transfer
    infer_instance

/-- No two comparisons are identified when the native functor is faithful. -/
theorem transfer_faithful [F.Faithful] : (P.transfer Q F).Faithful := by
  haveI : P.assembly.Faithful := P.fullyFaithful.faithful
  haveI : Q.iso.hom.toFunctor.Faithful := (Cat.equivOfIso Q.iso).faithful_functor
  unfold transfer
  infer_instance

end TablePresentation

namespace LocalSigned

/-- Keep the same comparison data, dropping the preservation test on the named diagrams. -/
def forgetDiagrams (m : Mode) (glue : Bool) (L : Type u) :
    LocalSigned.{u,v} m glue true L ⥤ LocalSigned.{u,v} m glue false L :=
  (SignedRecord.presentation m glue true L).transfer
    (SignedRecord.presentation m glue false L) (SignedRecord.forgetDiagrams m glue L)

/-- Forgetting the test erases no comparison, even between isomorphic context names. -/
theorem faithful_forgetDiagrams (m : Mode) (glue : Bool) (L : Type u) :
    (forgetDiagrams.{u,v} m glue L).Faithful := by
  haveI : (SignedRecord.forgetDiagrams.{u,v} m glue L).Faithful :=
    ⟨fun h => SignedRecord.forget_injective h⟩
  exact (SignedRecord.presentation m glue true L).transfer_faithful
    (SignedRecord.presentation m glue false L) (SignedRecord.forgetDiagrams m glue L)

end LocalSigned

namespace Examples

/-- Dropping the only target diagram blocks the lift of the signed projection. -/
theorem missing_diagram (m : Mode) :
    ¬ (SignedRecord.forgetDiagrams.{0,0} m true Unit).Full := by
  intro h
  obtain ⟨a, p, n⟩ := diagram_test m
  let X := signedRecord m true (ℤ × ℤ)
  let Y : SignedRecord m true true Unit := ⟨noDiagrams m⟩
  let F := SignedRecord.forgetDiagrams.{0,0} m true Unit
  let f : F.obj X ⟶ F.obj Y := ⟨a, p⟩
  obtain ⟨b, hb⟩ := h.map_surjective (X := X) (Y := Y) f
  have e : b.val = a := congrArg (fun t : F.obj X ⟶ F.obj Y => t.val) hb
  exact n (e ▸ b.property)

/-- The extra comparison in the pointwise convention is detected on the local tables. -/
theorem missing_diagram_local (m : Mode) :
    ¬ (LocalSigned.forgetDiagrams.{0,0} m true Unit).Full :=
  fun h => missing_diagram m
    (((SignedRecord.presentation.{0,0} m true true Unit).transfer_full_iff
      (SignedRecord.presentation m true false Unit)
      (SignedRecord.forgetDiagrams m true Unit)).mp h)

/-- The same obstruction survives forgetting the invariant identifications. -/
theorem missing_diagram_classes (m : Mode) :
    let T := (SignedRecord.choices.{0,0} m true true Unit).tables
      (SignedRecord.presentation m true true Unit)
    ¬ (T.forget ⋙ LocalSigned.forgetDiagrams m true Unit).Full := by
  intro T h
  exact missing_diagram_local m ((T.full_forget_comp_iff _).mp h)

end Examples

end SHIGURE.Reconstruction.Geometry
