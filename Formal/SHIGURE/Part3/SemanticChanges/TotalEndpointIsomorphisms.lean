import Formal.SHIGURE.Part3.SemanticChanges.ChangeCategory

/-! # Independent endpoint isomorphism data in the total category

The base comparison and the state isomorphism are chosen independently in
the original fibers. No total isomorphism or coherence certificate is part
of these inputs. The comparison's underlying total arrow retains exactly
its original theory and state components.
-/
universe u v w z
noncomputable section
namespace SHIGURE.SemanticChanges
open CategoryTheory

/-- Independent theory and state comparisons for Setting 7.1's actual total category. -/
structure TotalEndpointIso {J : Type u} [Category.{v} J]
    (F : TheorySemantics.{u,v,w,z} J) (X Y : TotalCategory F) where
  theoryIso : X.base ≅ Y.base
  stateIso : X.fiber ≅ (F.map theoryIso.hom.op.toLoc).toFunctor.obj Y.fiber

namespace TotalEndpointIso
variable {J : Type u} [Category.{v} J] {F : TheorySemantics.{u,v,w,z} J}
  {X Y : TotalCategory F}

/-- Form the actual total arrow from the independently supplied two isomorphisms. -/
def toHom (e : TotalEndpointIso F X Y) : X ⟶ Y :=
  ⟨e.theoryIso.hom, e.stateIso.hom⟩

/-- The underlying total arrow retains the entire original base comparison. -/
@[simp] theorem toHom_base (e : TotalEndpointIso F X Y) :
    e.toHom.base = e.theoryIso.hom := rfl

/-- The underlying total arrow retains the entire original state comparison. -/
@[simp] theorem toHom_state (e : TotalEndpointIso F X Y) :
    totalState F e.toHom = e.stateIso.hom := rfl

end TotalEndpointIso
end SHIGURE.SemanticChanges
