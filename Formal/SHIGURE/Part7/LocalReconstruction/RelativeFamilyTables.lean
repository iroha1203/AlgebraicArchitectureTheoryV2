import Formal.SHIGURE.Part7.LocalReconstruction.RelativeEvaluations
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeMarked
import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Moving

/-! # Inputwise tables for the relative reconstruction (§22.3)

A presentation names the two primitive categories, before selecting a
fixed identification and before testing a value. These are the readings
of admissible records and of ambient models. The local fiber is defined
by the two independent pullbacks of Construction 8.8. Neither its objects
nor its comparisons are supplied as part of a presentation.

## Implementation notes

Keep the record reading separate from the ambient model reading in Setting 22.4. Their
comparison on marks produces the domain of the second pullback in Construction 8.8.
Starting with tables of final solutions instead would assume away both independent
tests.
-/

noncomputable section

universe b h v u w m k i j l n

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory CategoryTheory.Limits ConstrainedChanges SolutionFamily

variable {U : Type b} [Category.{h} U] {R : Records.{b,h,v,u,w,m} U}

/-- The part of Setting 22.4 that precedes fixing endpoints and testing
the evaluation. Different universe levels are allowed for local tables. -/
structure Presentation (R : Records.{b,h,v,u,w,m} U) where
  /-- Independently admissible local records at each input. -/
  records : U → Cat.{j,i}
  /-- The category of model tables in the chosen coefficient mode. -/
  models : U → Cat.{l,n}
  /-- Primitive record comparison, before fixing a mark or imposing V. -/
  record (a : U) : R.changes.obj ⟨a⟩ ≌ records a
  /-- The model comparison of Theorem 22.2 or Theorem 22.2a. -/
  model (a : U) : R.models.obj ⟨a⟩ ≌ models a

namespace Presentation

/-- Record assembly reflects isomorphisms and the native record category
is a groupoid. No separate groupoid hypothesis on the tables is needed. -/
instance groupoid (P : Presentation.{b,h,v,u,w,m,i,j,l,n} R) (a : U) :
    IsGroupoid (P.records a) :=
  isGroupoid_of_reflects_iso (P.record a).inverse

variable (P : Presentation.{b,h,v,u,w,m,i,j,l,n} R)
  (A : Evaluation.{b,h,v,u,w,m,k} R)

/-- At each input the original comparison law supplies the source groupoid of the marked
fiber. -/
local instance native (a : U) : Groupoid (R.changes.obj ⟨a⟩) :=
  @Groupoid.ofIsGroupoid _ _ (R.groupoid a)

/-- The local groupoid is obtained from the record equivalence before any evaluation test. -/
local instance named (a : U) : Groupoid (P.records a) :=
  @Groupoid.ofIsGroupoid _ _ (P.groupoid a)

/-- The endpoint projection on the local primitive records. -/
abbrev endpoint (a : U) : P.records a ⥤ P.models a :=
  Marked.endpoint (P.record a) (P.model a) (R.endpoint.app a)

/-- Read the selected realization at the given input. -/
abbrev input (a : U) : P.models a := (P.model a).functor.obj (R.input a)

/-- The groupoid of actual local records and chosen identifications. -/
abbrev Fixed (a : U) := EndpointFiber (P.endpoint a) (P.input a)

/-- Apply the two readings at one input to the first pullback of Construction 8.8. -/
def readFixed (a : U) : R.Marked a ⥤ P.Fixed a :=
  Marked.reading (P.record a) (P.model a) (R.endpoint.app a) (R.input a)

/-- Lift the fixed identification back to the given model category while retaining the
record. -/
def assembleFixed (a : U) : P.Fixed a ⥤ R.Marked a :=
  Marked.assembly (P.record a) (P.model a) (R.endpoint.app a) (R.input a)

/-- The unit of the marked equivalence compares the native record with its two successive
readings. -/
def restore (a : U) : P.readFixed a ⋙ P.assembleFixed a ≅ 𝟭 _ :=
  Marked.restore (P.record a) (P.model a) (R.endpoint.app a) (R.input a)

/-- The counit identifies the recovered marks with the originally named ones. -/
def recover (a : U) : P.assembleFixed a ⋙ P.readFixed a ≅ 𝟭 _ :=
  Marked.recover (P.record a) (P.model a) (R.endpoint.app a) (R.input a)

/-- The entire evaluation graph and the independent membership table. -/
def tables (a : U) : EvaluationTables (P.Fixed a) (A.values.obj a) :=
  EvaluationTables.read (P.assembleFixed a) (A.atPoint a) (A.allowed.obj a)

/-- Evaluation of the local candidate before selecting an element of V. -/
theorem value (a : U) (x : P.Fixed a) :
    ((P.tables A a).evaluation.obj x).as =
      A.read a ((P.assembleFixed a).obj x).fst ((P.assembleFixed a).obj x).iso :=
  EvaluationTables.value (P.assembleFixed a) (A.atPoint a) (A.allowed.obj a) x

/-- Equation (22.5) on all marked records, including rejected ones. -/
theorem value_read (a : U) (x : R.Marked a) :
    ((P.tables A a).evaluation.obj ((P.readFixed a).obj x)).as = A.read a x.fst x.iso :=
  EvaluationTables.value_read (P.readFixed a) (P.assembleFixed a) (P.restore a)
    (A.atPoint a) (A.allowed.obj a) x

/-- The local predicate tests exactly the original set of allowed values in Equation (22.5). -/
theorem allowed_iff (a : U) (x : R.Marked a) :
    ((P.tables A a).evaluation.obj ((P.readFixed a).obj x)).as ∈ (P.tables A a).allowed ↔
      A.read a x.fst x.iso ∈ A.allowed.obj a :=
  EvaluationTables.allowed_iff (P.readFixed a) (P.assembleFixed a) (P.restore a)
    (A.atPoint a) (A.allowed.obj a) x

/-- Fixed condition and allowed evaluation are imposed on the local side. -/
abbrev Fiber (a : U) :=
  ConditionalFiber (P.endpoint a) (P.input a) (P.tables A a).evaluation (P.tables A a).allowed

/-- Equation (22.4) on an individual input. The forward direction here
assembles tables, so the inverse is the stated reading functor. -/
def fiberEquivalence (a : U) : P.Fiber A a ≌ A.family.obj ⟨a⟩ :=
  Evaluated.equivalence (P.readFixed a) (P.assembleFixed a) (P.restore a)
    (A.atPoint a) (A.allowed.obj a) (P.recover a)

/-- The record and the allowed value are unchanged except for their displayed names. -/
theorem components (a : U) (x : A.family.obj ⟨a⟩) :
    let y := (P.fiberEquivalence A a).inverse.obj x
    y.fst.fst = (P.record a).functor.obj x.fst.fst ∧
      y.fst.iso = (P.model a).functor.mapIso
        ((R.endpoint.app a).mapIso ((P.record a).unitIso.symm.app x.fst.fst) ≪≫ x.fst.iso) ∧
      y.snd.as.val = x.snd.as.val :=
  ⟨rfl,Marked.mark (P.record a) (P.model a) (R.endpoint.app a) (R.input a) x.fst,rfl⟩

/-- The entire Hom correspondence of (22.6) is the prescribed record map. -/
def homEquiv (a : U) (x y : A.family.obj ⟨a⟩) :
    (x ⟶ y) ≃ ((P.fiberEquivalence A a).inverse.obj x ⟶
      (P.fiberEquivalence A a).inverse.obj y) :=
  (P.fiberEquivalence A a).symm.fullyFaithfulFunctor.homEquiv

/-- The comparison on the underlying record agrees with its specified functor before either
pullback. -/
theorem homEquiv_record {a : U} {x y : A.family.obj ⟨a⟩} (f : x ⟶ y) :
    (P.homEquiv A a x y f).fst.fst = (P.record a).functor.map f.fst.fst := rfl

end Presentation

end SHIGURE.Reconstruction.Relative
