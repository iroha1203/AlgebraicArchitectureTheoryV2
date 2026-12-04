import Formal.SHIGURE.Part3.SemanticChanges.TotalEndpointRecovery
import Formal.SHIGURE.Part3.SemanticChanges.TotalEndpointInverse

/-! # The explicit state inverse recovered from an arbitrary total isomorphism

Setting 7.1's recovered state inverse is the pullback of the original inverse
state followed by the canonical κ/η round trip. Invertibility of the state
comes from the existing recovery construction; inverse uniqueness then uses
the original total isomorphism's hom-inverse equation.

Implementation notes: extracting the dependent state equation and cancelling
its base transport reuses the total category laws. A new pseudofunctor triangle
proof or extra coherence assumption is unnecessary.
-/
universe u v w z
noncomputable section
namespace SHIGURE.SemanticChanges
open CategoryTheory
namespace TotalEndpointIso
variable {J : Type u} [Category.{v} J] {F : TheorySemantics.{u,v,w,z} J}
  {X Y : TotalCategory F}

/-- The inverse of the recovered state comparison is the original inverse
state pulled back along the original theory hom, followed by the source's
canonical κ/η round trip. All inputs come from the original total isomorphism. -/
theorem ofIso_stateIso_inv (e : X ≅ Y) :
    (ofIso e).stateIso.inv =
      (F.map e.hom.base.op.toLoc).toFunctor.map e.inv.fiber ≫
        (roundTripIso F ((Pseudofunctor.CoGrothendieck.forget F).mapIso e)).hom.app
          X.fiber := by
  apply (cancel_epi (ofIso e).stateIso.hom).1
  rw [(ofIso e).stateIso.hom_inv_id, ofIso_stateIso_hom]
  symm
  have hb : e.hom.base ≫ e.inv.base = 𝟙 X.base :=
    congrArg (fun f : X ⟶ X => f.base) e.hom_inv_id
  have h := Pseudofunctor.CoGrothendieck.Hom.congr e.hom_inv_id
  have h' := congrArg
    (fun k : X.fiber ⟶
        (F.map ((e.hom ≫ e.inv).base).op.toLoc).toFunctor.obj X.fiber =>
      k ≫ eqToHom (by
        change (F.map (e.hom.base ≫ e.inv.base).op.toLoc).toFunctor.obj X.fiber = _
        simp only [hb, op_id, Quiver.Hom.id_toLoc]) ≫
        (F.mapId ⟨Opposite.op X.base⟩).hom.toNatTrans.app X.fiber) h
  simpa [roundTripIso_hom_app,
    Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
    Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber,
    Category.assoc, ← Cat.Hom₂.comp_app] using h'

end TotalEndpointIso
end SHIGURE.SemanticChanges
