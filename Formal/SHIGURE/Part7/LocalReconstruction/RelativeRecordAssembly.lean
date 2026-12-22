import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRuleComparisons
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeOutputComparisons

/-! # Assembling the actual names of admissible records (Setting 22.4)

## Implementation notes

An essentially surjective functor could choose the same representative
of two isomorphic records, even for the identity input arrow. A rule
parameter must keep its own graph entry. Specify the inverse on records
by the inverse of the data labels and reconstruct its maps using the
fully faithful raw reading. Both composites are equalities of functors
before passing to the two marked pullbacks. Choosing the equality isomorphisms directly
also fixes the unit and counit at the actual names.
-/

noncomputable section

universe u v w z

namespace SHIGURE.Reconstruction.Relative.Labels

open CategoryTheory ConstrainedChanges

variable {S : RuleShape.{u}} {R : RuleData.{u,v} S}
  [Groupoid.{w} (R.Data S.outputType)] (Q : AdmissibleData R)
  (d : Labels R) [Groupoid.{z} (d.Data S.outputType)]
  (F : R.Data S.outputType ⥤ d.Data S.outputType)
  (objects : ∀ x, F.obj x = d.data S.outputType x)

/-- Use the specified raw groupoid before testing the output predicate. -/
local instance : Groupoid.{z} ((d.view Q).rules.Data S.outputType) :=
  inferInstanceAs (Groupoid.{z} (d.Data S.outputType))

/-- The underlying local name determines the returned object even in a
groupoid with distinct isomorphic records. -/
def decode (y : AdmissibleGroupoid (d.view Q).rules (d.view Q).predicates) :
    AdmissibleGroupoid R Q :=
  ⟨(d.data S.outputType).symm y.obj, y.property⟩

/-- Re-reading this object fixes the supplied table with its own name. -/
theorem restrict_decode (y : AdmissibleGroupoid (d.view Q).rules (d.view Q).predicates) :
    (d.restrict Q F objects).obj (d.decode Q y) = y := by
  apply ObjectProperty.FullSubcategory.ext
  exact (objects _).trans ((d.data S.outputType).apply_symm_apply y.obj)

/-- The returned object has the exact original name on every admissible input. -/
theorem decode_restrict (x : AdmissibleGroupoid R Q) :
    d.decode Q ((d.restrict Q F objects).obj x) = x := by
  apply ObjectProperty.FullSubcategory.ext
  change (d.data S.outputType).symm (F.obj x.obj) = x.obj
  rw [objects, Equiv.symm_apply_apply]

variable [F.Full] [F.Faithful]

/-- Restore the comparison at the two recovered endpoints. -/
def reverse :
    AdmissibleGroupoid (d.view Q).rules (d.view Q).predicates ⥤ AdmissibleGroupoid R Q :=
  ReadingFunctor.reading (d.fullyFaithful Q F objects) (d.decode Q) (d.restrict_decode Q F objects)

/-- On every local arrow, returning and reading restores the original graph. -/
theorem reverse_restrict : d.reverse Q F objects ⋙ d.restrict Q F objects = 𝟭 _ :=
  ReadingFunctor.reading_assembly (d.fullyFaithful Q F objects) _ (d.restrict_decode Q F objects)

/-- Reading and returning recovers even the nonidentity automorphisms. -/
theorem restrict_reverse : d.restrict Q F objects ⋙ d.reverse Q F objects = 𝟭 _ :=
  ReadingFunctor.assembly_reading (d.fullyFaithful Q F objects) _ (d.restrict_decode Q F objects)
    (d.decode_restrict Q F objects)

/-- The equivalence with both specified functors and the exact inverse on names. -/
def records :
    AdmissibleGroupoid R Q ≌ AdmissibleGroupoid (d.view Q).rules (d.view Q).predicates where
  functor := d.restrict Q F objects
  inverse := d.reverse Q F objects
  unitIso := eqToIso (d.restrict_reverse Q F objects).symm
  counitIso := eqToIso (d.reverse_restrict Q F objects)
  functor_unitIso_comp x := by
    simp only [eqToIso.hom, eqToHom_app, eqToHom_map, eqToHom_trans, eqToHom_refl]
    rfl

end SHIGURE.Reconstruction.Relative.Labels

namespace SHIGURE.Reconstruction.Relative.RuleFields

open CategoryTheory ConstrainedChanges
attribute [local instance] outputGroupoid viewGroupoid

variable {S : RuleShape.{u}} {R : RuleData.{u,v} S}
  [Groupoid.{w} (R.Data S.outputType)] (d : RuleFields.{u,v,w,z} R) (Q : AdmissibleData R)

/-- Specify the inverse by the individual fields of the output record. -/
def exactRecords :
    AdmissibleGroupoid R Q ≌ d.Admitted Q :=
  @Labels.records S R _ Q d.labels _ d.reading (fun _ => rfl)
    d.readingIsEquivalence.full d.readingIsEquivalence.faithful

/-- On the full subcategory the inverse restores the original raw data. -/
theorem exactRecords_inverse_obj (x : d.Admitted Q) :
    ((d.exactRecords Q).inverse.obj x).obj = d.assembly.obj x.obj := rfl

/-- The inverse reads every comparison at its displayed source and target. -/
theorem exactRecords_inverse_map {x y : d.Admitted Q} (f : x ⟶ y) :
    ((d.exactRecords Q).inverse.map f).hom = d.assembly.map f.hom := by
  have h : (d.exactRecords Q).inverse ⋙ (d.exactRecords Q).functor = 𝟭 _ :=
    @Labels.reverse_restrict S R _ Q d.labels _ d.reading (fun _ => rfl)
      d.readingIsEquivalence.full d.readingIsEquivalence.faithful
  have he := congrArg (fun p => p.hom) (Functor.congr_hom h f)
  have h' := Functor.congr_hom d.assembly_reading f.hom
  letI := d.readingIsEquivalence.faithful
  apply d.reading.map_injective
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom] at he
  exact he.trans h'.symm

end SHIGURE.Reconstruction.Relative.RuleFields
