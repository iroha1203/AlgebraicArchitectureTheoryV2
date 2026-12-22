import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRecords
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRecordAssembly
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeDiagrams
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeReconstruction

/-! # From primitive rule and comparison tables to relative families

The input, record and model categories can use different presentations.
A row of data is selected before the marked and evaluated conditions.
Here we obtain the record rows directly from independently tested rule
tables and from raw comparisons with parameters and witnesses. The other
constructors apply to every category comparison of §22.2.

## Implementation notes

Use exact record assembly to keep isomorphic parameters with different names distinct.
Build the rows in Setting 22.4 before imposing a mark or testing an allowed value. A
strict comparison supplies its own round-trip arrow in the criterion. For a general
equivalence automatic invariance under all isomorphisms would be stronger than the
required comparison test.
-/

noncomputable section

universe u v w z b h m k i j l n r s

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory ConstrainedChanges SolutionFamily SemanticChanges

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

/-- Input realizations retaining just the specified invertible comparisons. -/
def core (N : Row X) : Row (ModelGroupoid X) := ofEquivalence N.reading.core

/-- All changes, with the state maps unrestricted and the endpoint
comparisons invertible. -/
def changes (N : Row X) : Row (ChangeGroupoid X) := ofEquivalence (Changes.all N.reading)

/-- Retain arbitrary extra witness data in the primitive comparison. -/
def witnesses (N : Row.{u,v,w,z} X) {W : Type r} [Groupoid.{s} W] {W' : Type i} [Groupoid.{j} W']
    (L : W ≌ W') : Row (ChangeGroupoid X × W) :=
  ofEquivalence (Y := ChangeGroupoid N.tables × W') (witnessed N.reading L)

/-- The marked-arrow comparison determined by this row, at either endpoint. -/
def fixed (N : Row X) (p : EndpointChoice) (a : ModelGroupoid X) :
    EndpointFiber (p.functor X) a ≌
      EndpointFiber (p.functor N.tables) (N.reading.functor.core.obj a) :=
  letI := Changes.fixed_isEquivalence N.reading p a
  (Changes.fixed N.reading.functor p a).asEquivalence

/-- Every ordinary edge in a named completion is read by this row. -/
def completion (N : Row X) {J : Type b} [Category.{h} J] {K : Type m} [Category.{k} K]
    (ι : K ⥤ J) (d : K ⥤ X) (d' : K ⥤ N.tables) (δ : d ⋙ N.reading.functor ≅ d') :
    DiagramCompletion ι d ≌ DiagramCompletion ι d' :=
  letI := Diagrams.isEquivalence ι d N.reading δ
  (Diagrams.reading ι d N.reading.functor δ).asEquivalence

/-- Strict recovery of model arrows passes to the core and to the full
arrow category, before choosing any admissibility or witness condition. -/
theorem core_recovery (N : Row X) (e : N.reading.functor ⋙ N.reading.inverse = 𝟭 X) :
    N.core.reading.functor ⋙ N.core.reading.inverse = 𝟭 (ModelGroupoid X) := by
  change (N.reading.functor ⋙ N.reading.inverse).core = _
  rw [e]
  rfl

/-- Strict recovery passes from the model comparison to its arrow groupoid. -/
theorem changes_recovery (N : Row X) (e : N.reading.functor ⋙ N.reading.inverse = 𝟭 X) :
    N.changes.reading.functor ⋙ N.changes.reading.inverse = 𝟭 (ChangeGroupoid X) := by
  change mapChanges (N.reading.functor ⋙ N.reading.inverse) = _
  rw [e]
  rfl

section Criteria

variable [IsGroupoid X] (t : Criteria X)

/-- The given equivalence transports invertibility to every local comparison. -/
instance isGroupoid (N : Row X) : IsGroupoid N.tables :=
  isGroupoid_of_reflects_iso N.reading.inverse

/-- Apply arbitrary comparison and admissibility tests to the primitive row.
Only stability of these tests at the specified round trip of names is needed. -/
def tested (N : Row X) (h : t.Renaming N.reading) : Row t.Record :=
  letI := t.isEquivalence N.reading h
  ofEquivalence (t.reading N.reading h).asEquivalence

/-- With strict reading and assembly both tests follow from identities. -/
def strictTests {Y : Type u} [Category.{v} Y] [IsGroupoid Y]
    (e : Cat.of X ≅ Cat.of Y) : Row t.Record :=
  letI := t.isEquivalence (Y := Y) (Cat.equivOfIso e) (t.strict e)
  ofEquivalence (t.reading (Y := Y) _ (t.strict e)).asEquivalence

/-- A strict first round trip suffices even if the table category lives
in a larger universe, as in the natural polynomial mode. Use that equality
for the unit, preserving the prescribed reading and assembly functors. -/
def exactReading (N : Row X) (e : N.reading.functor ⋙ N.reading.inverse = 𝟭 X) :
    X ≌ N.tables :=
  (CategoryTheory.Equivalence.mk N.reading.inverse N.reading.functor
    N.reading.counitIso.symm (eqToIso e)).symm

/-- The equality of the native round trip supplies the permitted reflexivity comparison. -/
theorem exact_renaming (N : Row X) (e : N.reading.functor ⋙ N.reading.inverse = 𝟭 X) :
    t.Renaming (N.exactReading e) := by
  intro x hx
  have id : ∀ (y : X) (q : x = y), t.objects.value y ∧ (t.arrows _ _).value (eqToHom q) := by
    intro y q
    subst y
    exact ⟨hx,t.refl hx⟩
  change t.objects.value _ ∧ (t.arrows _ _).value ((eqToIso e).inv.app x)
  rw [eqToIso.inv,eqToHom_app]
  exact id _ _

/-- No renaming condition is an input when the primitive maps are
strictly recovered, irrespective of the size of the two categories. -/
def exactTests (N : Row X) (e : N.reading.functor ⋙ N.reading.inverse = 𝟭 X) : Row t.Record :=
  letI := t.isEquivalence (N.exactReading e) (exact_renaming t N e)
  ofEquivalence (t.reading _ (exact_renaming t N e)).asEquivalence

/-- Testing the read record gives precisely the input object test when recovery is strict. -/
theorem exact_iff (N : Row X) (e : N.reading.functor ⋙ N.reading.inverse = 𝟭 X) (x : X) :
    t.objects.value x ↔ (t.read (N.exactReading e)).objects.value (N.reading.functor.obj x) := by
  change t.objects.value x ↔ t.objects.value ((N.reading.functor ⋙ N.reading.inverse).obj x)
  rw [e]
  rfl

end Criteria

/-- In every mode with exact primitive recovery a test on arbitrary
changes can be evaluated before or after reading the entire arrow,
including when its state map is noninvertible. -/
theorem change_iff (N : Row X) (e : N.reading.functor ⋙ N.reading.inverse = 𝟭 X)
    (Q : Criteria (ChangeGroupoid X)) (x : ChangeGroupoid X) :
    Q.objects.value x ↔ (Q.read (N.changes.exactReading (N.changes_recovery e))).objects.value
      ((mapChanges N.reading.functor).obj x) :=
  exact_iff Q N.changes (N.changes_recovery e) x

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
