import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Comparison

/-! # Restricting a solution to a compatible family of local data

## Implementation notes

The target of restriction is itself a Construction 20.5 family. Its records
contain the overlap isomorphisms and the cocycle required by Chapter 10.
Specify the restriction before imposing the descent hypotheses. The endpoint
square and the fixed identification may both be nontrivial, and compatibility
is required on primitive evaluations of marked records.
-/

universe b h v u w m k b' h' v' u' w' m' k'

noncomputable section

namespace SHIGURE.SolutionFamily

open CategoryTheory SHIGURE.ConstrainedChanges

variable {U : Type b} [Category.{h} U] {U' : Type b'} [Category.{h'} U']
  {R : Records.{b,h,v,u,w,m} U} {S : Records.{b',h',v',u',w',m'} U'}
  {A : Evaluation.{b,h,v,u,w,m,k} R} {B : Evaluation.{b',h',v',u',w',m',k'} S}
  {a : U} {b : U'}

/-- Primitive restriction between inputs for the two families in §20.5.
The conditions imposed here suffice to send solutions to local solutions. -/
structure Restriction (A : Evaluation R) (B : Evaluation S) (a : U) (b : U') where
  /-- Restrict admissible records and all their comparisons. -/
  records : R.changes.obj ⟨a⟩ ⥤ S.changes.obj ⟨b⟩
  /-- Restrict models. -/
  models : R.models.obj ⟨a⟩ ⥤ S.models.obj ⟨b⟩
  /-- The endpoint is preserved up to the indicated natural comparison. -/
  endpoint : records ⋙ S.endpoint.app b ≅ R.endpoint.app a ⋙ models
  /-- Identify the restricted global input with the specified local one. -/
  mark : models.obj (R.input a) ≅ S.input b
  /-- Restrict evaluation values. -/
  values : A.values.obj a → B.values.obj b
  /-- Restriction preserves the allowed values. -/
  allowed : ∀ x, x ∈ A.allowed.obj a → values x ∈ B.allowed.obj b
  /-- The primitive evaluation square at the actual endpoint mark. -/
  read (c : R.changes.obj ⟨a⟩) (α : (R.endpoint.app a).obj c ≅ R.input a) :
    B.read b (records.obj c) (endpoint.app c ≪≫ models.mapIso α ≪≫ mark) =
      values (A.read a c α)

namespace Restriction

/-- The records already carry all inverses required by Construction 8.8. -/
local instance recordGroupoid (a : U) : Groupoid (R.changes.obj ⟨a⟩) :=
  @Groupoid.ofIsGroupoid _ _ (R.groupoid a)

variable (d : Restriction A B a b)

/-- Restrict a marked record before testing its value. -/
abbrev marked : R.Marked a ⥤ S.Marked b :=
  endpointFiberMap d.records d.models d.endpoint _ _ d.mark

/-- The square on evaluations follows from the primitive evaluation equation.
Naturality includes every comparison of marked records. -/
def square : d.marked ⋙ B.atPoint b ≅
    A.atPoint a ⋙ Discrete.functor (fun x => Discrete.mk (d.values x)) :=
  NatIso.ofComponents (fun x => Discrete.eqToIso (d.read x.fst x.iso))
    (by intros; apply Subsingleton.elim)

/-- Restriction of the actual solutions in Construction 20.5. -/
def solutions : A.family.obj ⟨a⟩ ⥤ B.family.obj ⟨b⟩ :=
  conditionalFiberMap d.records d.models d.endpoint _ _ d.mark d.values
    (A.allowed.obj a) (B.allowed.obj b) d.allowed (A.atPoint a) (B.atPoint b) d.square

/-- A global solution gives its restricted record, both comparisons in
the mark, and the restricted allowed value. -/
theorem solutions_obj (x : A.family.obj ⟨a⟩) :
    (d.solutions.obj x).fst.fst = d.records.obj x.fst.fst ∧
    (d.solutions.obj x).fst.iso.hom =
      d.endpoint.hom.app x.fst.fst ≫ d.models.map x.fst.iso.hom ≫ d.mark.hom ∧
    (d.solutions.obj x).snd.as.val = d.values x.snd.as.val :=
  ⟨rfl, rfl, rfl⟩

/-- Every comparison is restricted by the record functor. -/
theorem solutions_map {x y : A.family.obj ⟨a⟩} (f : x ⟶ y) :
    (d.solutions.map f).fst.fst = d.records.map f.fst.fst := rfl

end Restriction

end SHIGURE.SolutionFamily
