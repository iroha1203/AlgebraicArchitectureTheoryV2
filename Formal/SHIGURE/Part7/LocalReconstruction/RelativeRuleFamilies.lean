import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRecordAssembly
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeReconstruction

/-! # From primitive rule and comparison tables to relative families

The input, record and model categories can use different presentations.
A row of data is selected before the marked and evaluated conditions.
Here the record rows come from independently tested rule tables.

## Implementation notes

Use the prescribed record assembly to keep isomorphic parameters with
different names distinct. Construct each equivalence before imposing a
mark or testing an allowed value, as required by Setting 22.4.
-/

noncomputable section

universe u v w z b h m k i j l n r s

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory ConstrainedChanges SolutionFamily

/-- The local data category and the reading attached to one primitive
category of Setting 22.4, before marking an endpoint or evaluating a solution. -/
structure Row (X : Type u) [Category.{v} X] where
  /-- Primitive categories may have different object and morphism universes. -/
  tables : Cat.{z,w}
  /-- The comparison of the individual data, including their comparisons. -/
  reading : X ≌ tables

namespace Row

variable {X : Type u} [Category.{v} X]

/-- A strict comparison such as the native total comparison. -/
def ofIso {Y : Type u} [Category.{v} Y] (e : Cat.of X ≅ Cat.of Y) : Row X :=
  ⟨Cat.of Y,Cat.equivOfIso e⟩

/-- A category isomorphism supplies literal recovery on the native side. -/
theorem ofIso_recovery {Y : Type u} [Category.{v} Y] (e : Cat.of X ≅ Cat.of Y) :
    (ofIso e).reading.functor ⋙ (ofIso e).reading.inverse = 𝟭 X :=
  congrArg (fun f => f.toFunctor) e.hom_inv_id

/-- A comparison with explicit renamings or different universe levels. -/
def ofEquivalence {Y : Type w} [Category.{z} Y] (e : X ≌ Y) : Row X :=
  ⟨Cat.of Y,e⟩

section Rules

variable {S : RuleShape.{u}} {R : RuleData.{u,v} S}
  [Groupoid.{w} (R.Data S.outputType)] (Q : AdmissibleData R)
  (d : Labels R) [Groupoid.{z} (d.Data S.outputType)]
  (F : R.Data S.outputType ⥤ d.Data S.outputType)
  (objects : ∀ x, F.obj x = d.data S.outputType x)
  [F.Full] [F.Faithful]

/-- Use the specified groupoid of output records on the local rule table before restricting
to admissible objects. -/
local instance : Groupoid.{z} ((d.view Q).rules.Data S.outputType) :=
  inferInstanceAs (Groupoid.{z} (d.Data S.outputType))

/-- From the raw Hom correspondence, the type and parameter labels and
the declared rule tables. No comparison on solutions enters this row. -/
def rules : Row (AdmissibleGroupoid R Q) :=
  ofEquivalence (d.records Q F objects)

/-- The object entry is computed by the raw reading, including on records
that have no generating rule expression. -/
theorem rules_data (x : AdmissibleGroupoid R Q) :
    ((rules Q d F objects).reading.functor.obj x).obj = d.data S.outputType x.obj :=
  objects x.obj

/-- All declared comparison components are read by their given map. -/
theorem rules_map {x y : AdmissibleGroupoid R Q} (f : x ⟶ y) :
    ((rules Q d F objects).reading.functor.map f).hom = F.map f.hom := rfl

/-- A local record is assembled using the inverse label at its own name. -/
theorem rules_inverse (x : AdmissibleGroupoid (d.view Q).rules (d.view Q).predicates) :
    ((rules Q d F objects).reading.inverse.obj x).obj = (d.data S.outputType).symm x.obj := rfl

/-- Every original admissible record and comparison is restored. -/
theorem rules_read_assemble :
    (rules Q d F objects).reading.functor ⋙ (rules Q d F objects).reading.inverse = 𝟭 _ :=
  d.restrict_reverse Q F objects

/-- Every local admissible record and comparison is restored. -/
theorem rules_assemble_read :
    (rules Q d F objects).reading.inverse ⋙ (rules Q d F objects).reading.functor = 𝟭 _ :=
  d.reverse_restrict Q F objects

end Rules

section Family

variable {U : Type b} [Category.{h} U] {R : Records.{b,h,v,u,w,m} U}
  (H : ∀ a : U, Row.{u,v,i,j} (R.changes.obj ⟨a⟩))
  (M : ∀ a : U, Row.{m,w,n,l} (R.models.obj ⟨a⟩))

/-- The unmarked part of Setting 22.4. Groupoid structure on the local
records follows from reflection of isomorphisms by record assembly. -/
def presentation : Presentation R where
  records a := (H a).tables
  models a := (M a).tables
  record a := (H a).reading
  model a := (M a).reading

variable (A : Evaluation.{b,h,v,u,w,m,k} R) (N : Row.{b,h,r,s} U)

/-- Theorem 22.5 for the supplied primitive rows. The category of solutions
and its comparison are derived on both sides. -/
def reconstruct : A.Total ≌ (presentation H M).Local A N.reading :=
  (presentation H M).equivalence A N.reading

/-- The projection is the specified primitive input reading on every arrow. -/
theorem reconstruct_base {x y : A.Total} (f : x ⟶ y) :
    ((reconstruct H M A N).functor.map f).base = N.reading.functor.map f.base := rfl

end Family

end Row

end SHIGURE.Reconstruction.Relative
