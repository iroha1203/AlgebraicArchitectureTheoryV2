import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFields
import Formal.SHIGURE.Part7.LocalReconstruction.ReadingFunctor
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRuleComparisons

/-! # Recovering the whole raw groupoid of a rule family (Setting 22.4)

## Implementation notes

There is one query format for each primitive type and parameter. For
the output we specify a separate format for each *component comparison*.
No local category, comparison functor or lifting of admissible comparisons
is part of this input. In particular, the two endpoints used when asking
a comparison question are recovered before the independent predicate.
The directed graph and dependent witness constructions provide these
formats for the actual raw records of Definition 8.1.
-/

noncomputable section

universe u v w z

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory Geometry ConstrainedChanges

variable {S : RuleShape.{u}} {R : RuleData.{u,v} S} [Groupoid.{w} (R.Data S.outputType)]

/-- A primitive declaration on the input types and parameters, and on comparisons
of raw outputs. These rows are fixed independently of all admissibility tests. -/
structure RuleFields (R : RuleData.{u,v} S) [Groupoid.{w} (R.Data S.outputType)] where
  /-- Questions at each type, including the raw output. -/
  data : ∀ i, Rows.{v,v} (R.Data i)
  /-- Questions at each generating rule. -/
  parameter : ∀ r, Rows.{v,v} (R.Parameter r)
  /-- Comparison questions on raw components, even for inadmissible records. -/
  comparison : ∀ x y : R.Data S.outputType, Rows.{w,z} (x ⟶ y)

namespace RuleFields

/-- Choose the given complete output declaration, leaving the other types
and parameters to their own independent primitive declarations. -/
def install (p : Fields.{v,w,z} (R.Data S.outputType))
    (aux : ∀ i, Rows.{v,v} (R.Data i)) (params : ∀ r, Rows.{v,v} (R.Parameter r)) :
    RuleFields.{u,v,w,z} R := by
  classical
  exact ⟨Function.update aux S.outputType p.objects, params, p.arrows⟩

/-- The auxiliary format cannot replace the raw record at the output type. -/
theorem install_output (p : Fields.{v,w,z} (R.Data S.outputType))
    (aux : ∀ i, Rows.{v,v} (R.Data i)) (params : ∀ r, Rows.{v,v} (R.Parameter r)) :
    (install p aux params).data S.outputType = p.objects := by
  classical
  exact Function.update_self S.outputType p.objects aux

variable (d : RuleFields.{u,v,w,z} R)

/-- An answer consists only of the independent tables at the specified type. -/
structure Answer (i : S.TypeName) where
  /-- Compatible finite answers in the specified format. -/
  tables : (d.data i).Data

/-- Interpret the raw names used in the domain, output and admission queries. -/
def labels : Labels R where
  Data := d.Answer
  Parameter r := (d.parameter r).Data
  data i := (d.data i).assemble.symm.trans
    ⟨Answer.mk, Answer.tables, fun _ => rfl, fun _ => rfl⟩
  parameter r := (d.parameter r).assemble.symm

/-- The raw comparison rows at the two recovered names. -/
def maps (x y : d.Answer S.outputType) :
    Rows.{w,z} ((d.labels.data _).symm x ⟶ (d.labels.data _).symm y) :=
  d.comparison _ _

/-- Comparisons are independent primitive tables. Inverse and composition use
the unique outputs of their components, before any membership restriction. -/
instance answerGroupoid : Groupoid.{z} (d.Answer S.outputType) where
  Hom x y := (d.maps x y).Data
  id x := (d.maps x x).assemble.symm (𝟙 _)
  comp {x y z} f g := (d.maps x z).assemble.symm
    ((d.maps x y).assemble f ≫ (d.maps y z).assemble g)
  inv {x y} f := (d.maps y x).assemble.symm (Groupoid.inv ((d.maps x y).assemble f))
  id_comp {x y} f := by
    apply (d.maps x y).assemble.injective
    simp only [Equiv.apply_symm_apply, Category.id_comp]
  comp_id {x y} f := by
    apply (d.maps x y).assemble.injective
    simp only [Equiv.apply_symm_apply, Category.comp_id]
  assoc {x y z t} f g h := by
    apply (d.maps x t).assemble.injective
    simp only [Equiv.apply_symm_apply, Category.assoc]
  comp_inv {x y} f := by
    apply (d.maps x x).assemble.injective
    simp only [Equiv.apply_symm_apply, Groupoid.comp_inv]
  inv_comp {x y} f := by
    apply (d.maps y y).assemble.injective
    simp only [Equiv.apply_symm_apply, Groupoid.inv_comp]

/-- Assembly on raw outputs includes the comparisons of all chosen witnesses. -/
def assembly : d.Answer S.outputType ⥤ R.Data S.outputType where
  obj := (d.labels.data _).symm
  map {x y} := (d.maps x y).assemble
  map_id x := (d.maps x x).assemble.apply_symm_apply _
  map_comp {x _ z} _ _ := (d.maps x z).assemble.apply_symm_apply _

/-- All comparisons, with endpoints fixed, have unique primitive readings. -/
def fullyFaithful : d.assembly.FullyFaithful where
  preimage {x y} := (d.maps x y).assemble.symm
  map_preimage {x y} := (d.maps x y).assemble.apply_symm_apply
  preimage_map {x y} := (d.maps x y).assemble.symm_apply_apply

/-- Read each raw record by its prescribed primitive queries. -/
def reading : R.Data S.outputType ⥤ d.Answer S.outputType :=
  ReadingFunctor.reading d.fullyFaithful (d.labels.data _) (d.labels.data _).symm_apply_apply

/-- The whole raw record and its comparison are recovered by assembly. -/
theorem reading_assembly : d.reading ⋙ d.assembly = 𝟭 _ :=
  ReadingFunctor.reading_assembly d.fullyFaithful _ (d.labels.data _).symm_apply_apply

/-- Every compatible local family returns unchanged, including negative slots. -/
theorem assembly_reading : d.assembly ⋙ d.reading = 𝟭 _ :=
  ReadingFunctor.assembly_reading d.fullyFaithful _ (d.labels.data _).symm_apply_apply
    (d.labels.data _).apply_symm_apply

/-- No fullness, faithfulness or comparison functor is an input. -/
instance readingIsEquivalence : d.reading.IsEquivalence :=
  (CategoryTheory.Equivalence.mk d.reading d.assembly
    (eqToIso d.reading_assembly.symm) (eqToIso d.assembly_reading)).isEquivalence_functor

end RuleFields

end SHIGURE.Reconstruction.Relative
