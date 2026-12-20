import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentDiscreteOrders
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Evaluation

/-! # Gluing on the original projection and comparison of reconstructions

## Implementation notes

The equivalences with the strict and marked fibers of Construction 20.5
use the existing unit comparisons. A chosen reconstruction of each record
can also be retained. Two such reconstructions have the comparison of
Theorem 10.6 and satisfy both fixed equations of Theorem 10.8.
-/

universe b h v u w m k b' h' v' u' w' m' k'

noncomputable section

namespace SHIGURE.SolutionFamily

open CategoryTheory SHIGURE.ConstrainedChanges

variable {U : Type b} [Category.{h} U] {U' : Type b'} [Category.{h'} U']
  {R : Records.{b,h,v,u,w,m} U} {S : Records.{b',h',v',u',w',m'} U'}
  {A : Evaluation.{b,h,v,u,w,m,k} R} {B : Evaluation.{b',h',v',u',w',m',k'} S}
  {a : U} {b : U'}

namespace Restriction

open SHIGURE.Reconstruction

/-- Use the canonical inverse on the original record comparisons. -/
local instance recordsGroupoid (a : U) : Groupoid (R.changes.obj ⟨a⟩) :=
  @Groupoid.ofIsGroupoid _ _ (R.groupoid a)

variable (d : Restriction A B a b) (k : d.LocalValues)
  [d.records.IsEquivalence] [d.models.Full] [d.models.Faithful]

/-- Gluing and restriction as an equivalence on the actual projection fibers. -/
def strictGluing : A.projection.Fiber a ≌ B.projection.Fiber b :=
  (A.strictEquivalence a).symm.trans ((d.gluing k).trans (B.strictEquivalence b))

/-- The same correspondence keeps the additional mark in the two-fiber. -/
def twoGluing : EndpointFiber A.projection a ≌ EndpointFiber B.projection b :=
  (A.conditionalTwo a).trans ((d.gluing k).trans (B.conditionalTwo b).symm)

/-- Every compatible local solution glues, with an identification of its
restriction with the local datum, including all overlap comparisons. -/
def glue (x : B.family.obj ⟨b⟩) : Lift d.solutions x :=
  ⟨(d.gluing k).inverse.obj x, (d.gluing k).counitIso.app x⟩

/-- Restriction after gluing respects every local comparison. -/
theorem glue_comparison {x y : B.family.obj ⟨b⟩} (f : x ⟶ y) :
    d.solutions.map ((d.gluing k).inverse.map f) ≫ (d.glue k y).localIso.hom =
      (d.glue k x).localIso.hom ≫ f :=
  (d.gluing k).counitIso.hom.naturality f

variable (F G : ∀ X, Lift d.records X)

/-- Reconstruct the marked solution using a specified reconstruction order for
the underlying records. -/
def byOrder (x : B.family.obj ⟨b⟩) : Lift d.solutions x :=
  EvaluatedDescent.discreteOrder d.endpoint d.mark (d.valueEquiv k)
    (A.allowed.obj a) (B.allowed.obj b) (d.value_test k) d.square F x

omit [d.records.IsEquivalence] in
/-- The reconstruction keeps the chosen global record and its local comparison. -/
theorem byOrder_record (x : B.family.obj ⟨b⟩) :
    (d.byOrder k F x).obj.fst.fst = (F x.fst.fst).obj ∧
    (d.byOrder k F x).localIso.hom.fst.fst = (F x.fst.fst).localIso.hom := ⟨rfl, rfl⟩

/-- Changing the order of gluing induces a natural isomorphism on solutions. -/
def exchange :
    letI := d.effective k
    Reconstruction.functor (d.byOrder k F) ≅ Reconstruction.functor (d.byOrder k G) :=
  letI := d.effective k
  EvaluatedDescent.discreteXi d.endpoint d.mark (d.valueEquiv k)
    (A.allowed.obj a) (B.allowed.obj b) (d.value_test k) d.square F G

/-- The exchange on records is the original comparison, and both the
endpoint equation and the allowed value are retained. -/
theorem exchange_fixed (x : B.family.obj ⟨b⟩) :
    ((d.exchange k F G).hom.app x).fst.fst =
        (Reconstruction.comparison F G).hom.app x.fst.fst ∧
    (R.endpoint.app a).map ((Reconstruction.comparison F G).hom.app x.fst.fst) ≫
        (d.byOrder k G x).obj.fst.iso.hom = (d.byOrder k F x).obj.fst.iso.hom ∧
    (d.byOrder k F x).obj.snd.as = (d.byOrder k G x).obj.snd.as :=
  ⟨EvaluatedDescent.discrete_record d.endpoint d.mark (d.valueEquiv k)
      (A.allowed.obj a) (B.allowed.obj b) (d.value_test k) d.square F G x,
    EvaluatedDescent.discrete_fixed d.endpoint d.mark (d.valueEquiv k)
      (A.allowed.obj a) (B.allowed.obj b) (d.value_test k) d.square F G x⟩

end Restriction

end SHIGURE.SolutionFamily
