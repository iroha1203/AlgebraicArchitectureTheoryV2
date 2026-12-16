import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalInput

/-! # Comparing completions with the original grid exchange in Theorem 10.8 -/

noncomputable section
namespace SHIGURE.RealizedLocal
open CategoryTheory ConstrainedChanges EvaluatedDescent PrimitiveLocal Reconstruction
universe u v w t i j
variable {A : Type u} [Category.{v} A] {B : Type w} [Category.{t} B]
  {J : Type i} [Category.{j} J]
universe m n
namespace Input
variable (D : Input J A B) {K : Type m} [Category.{n} K] (ι : K ⥤ J) (d : K ⥤ A)
attribute [local instance] equiv

/-- On each vertex the completion exchange is the original grid exchange. -/
theorem completion_vertex (X : DiagramCompletion ι (d ⋙ D.R)) (j : J) :
    ((DiagramDescent.exchange ι d D.R D.UC D.CU).hom.app X).fst.iso.hom.app j =
      D.xi.hom.app (X.fst.of.obj j) :=
  DiagramDescent.vertex ι d D.R D.UC D.CU X j

/-- On the entire fixed subdiagram the prescribed identification is preserved. -/
theorem completion_fixed (X : DiagramCompletion ι (d ⋙ D.R)) :
    Functor.isoWhiskerLeft ι
      ((DiagramDescent.exchange ι d D.R D.UC D.CU).hom.app X).fst.iso ≪≫
      fixedIdentification ι d (DiagramDescent.recover ι d D.R D.CU X).obj =
        fixedIdentification ι d (DiagramDescent.recover ι d D.R D.UC X).obj :=
  DiagramDescent.fixed ι d D.R D.UC D.CU X

end Input
end SHIGURE.RealizedLocal
