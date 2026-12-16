import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalChange

/-! # The two projections and the fixed endpoint in Theorem 10.8 -/

noncomputable section
namespace SHIGURE.RealizedLocal
open CategoryTheory ConstrainedChanges EvaluatedDescent PrimitiveLocal Reconstruction
universe u v w t i j
variable {A : Type u} [Category.{v} A] {B : Type w} [Category.{t} B]
  {J : Type i} [Category.{j} J]
universe m n
namespace Input
variable (D : Input J A B) (H : Tests J)
  {K : Type m} [Category.{n} K]
  {H' : Tests K} {V : K → ObjectProperty A} {W : K → ObjectProperty B}
  (k : Local (DiagramDescent.diagrams K D.R) (accepts H' V) (accepts H' W))
  (x : J) (a : Core A)
  {E : EndpointFiber (endpoint H D.P x) a ⥤ Record K A}
  {E' : EndpointFiber (endpoint H D.Q x) (D.R.core.obj a) ⥤ Record K B}
  (z : MarkedDescent.restrict (square (D.records H) x) (Iso.refl (D.R.core.obj a)) ⋙ E' ≅
    E ⋙ DiagramDescent.diagrams K D.R)
attribute [local instance] equiv

variable (X : Limits.CategoricalPullback E' (accepts H' W).ι)

/-- The record component at every vertex is exactly the original grid comparison. -/
theorem record_vertex (y : J) :
    ((D.changeXi H k x a z).hom.app X).fst.fst.hom.iso.hom.app y =
      D.xi.hom.app (X.fst.fst.obj.of.obj y) := by
  letI : D.R.core.IsEquivalence :=
    (inferInstance : D.R.asEquivalence.core.functor.IsEquivalence)
  have h := raw (D.records H) k (square (D.records H) x) (Iso.refl (D.R.core.obj a)) z
    (DiagramDescent.liftDiagram D.UC) (DiagramDescent.liftDiagram D.CU)
    (DiagramDescent.liftDiagram D.UC) (DiagramDescent.liftDiagram D.CU) X
  letI := DiagramDescent.effective D.R J
  refine (congrArg (fun f : (DiagramDescent.liftDiagram D.UC X.fst.fst.obj).obj ⟶
    (DiagramDescent.liftDiagram D.CU X.fst.fst.obj).obj => f.iso.hom.app y) h).trans ?_
  apply (D.UC (X.fst.fst.obj.of.obj y)).xi_unique (D.CU (X.fst.fst.obj.of.obj y))
  exact congrArg (fun f : (DiagramDescent.diagrams J D.R).obj
    (DiagramDescent.liftDiagram D.UC X.fst.fst.obj).obj ⟶ X.fst.fst.obj => f.iso.hom.app y)
      ((DiagramDescent.liftDiagram D.UC X.fst.fst.obj).xi_comm (DiagramDescent.liftDiagram D.CU X.fst.fst.obj))

/-- Evaluation vertices retain the same exchange, including witness vertices. -/
theorem value_vertex (y : K) :
    ((D.changeXi H k x a z).hom.app X).snd.hom.iso.hom.app y =
      D.xi.hom.app (X.snd.obj.of.obj y) := by
  letI : D.R.core.IsEquivalence :=
    (inferInstance : D.R.asEquivalence.core.functor.IsEquivalence)
  have h := evaluated (D.records H) k (square (D.records H) x) (Iso.refl (D.R.core.obj a)) z
    (DiagramDescent.liftDiagram D.UC) (DiagramDescent.liftDiagram D.CU)
    (DiagramDescent.liftDiagram D.UC) (DiagramDescent.liftDiagram D.CU) X
  letI := DiagramDescent.effective D.R K
  refine (congrArg (fun f : (DiagramDescent.liftDiagram D.UC X.snd.obj).obj ⟶
    (DiagramDescent.liftDiagram D.CU X.snd.obj).obj => f.iso.hom.app y) h).trans ?_
  apply (D.UC (X.snd.obj.of.obj y)).xi_unique (D.CU (X.snd.obj.of.obj y))
  exact congrArg (fun f : (DiagramDescent.diagrams K D.R).obj
    (DiagramDescent.liftDiagram D.UC X.snd.obj).obj ⟶ X.snd.obj => f.iso.hom.app y)
      ((DiagramDescent.liftDiagram D.UC X.snd.obj).xi_comm (DiagramDescent.liftDiagram D.CU X.snd.obj))

end Input
end SHIGURE.RealizedLocal
