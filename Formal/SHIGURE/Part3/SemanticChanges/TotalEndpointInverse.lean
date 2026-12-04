import Formal.SHIGURE.Part3.SemanticChanges.TotalEndpointCartesian

/-! # Explicit inverse states for independent endpoint isomorphisms

The round-trip comparison uses the original pseudofunctor's composition and
identity comparisons, including its equality transport. The inverse-state
formula is derived from the existing Cartesian inverse by uniqueness.

Implementation notes: retaining the non-strict composition comparison permits
arbitrary `TheorySemantics`. The Cartesian construction supplies invertibility;
no separate triangle identity or chosen coherence certificate is an input.
-/
universe u v w z
noncomputable section
namespace SHIGURE.SemanticChanges
open CategoryTheory
variable {J : Type u} [Category.{v} J] (F : TheorySemantics.{u,v,w,z} J)

/-- Setting 7.1's canonical source round trip, built from κ, base cancellation,
and η. This API comparison uses only the original pseudofunctor and base iso. -/
def roundTripIso {a b : J} (e : a ≅ b) :
    (F.map e.inv.op.toLoc).toFunctor ⋙ (F.map e.hom.op.toLoc).toFunctor ≅
      𝟭 (F.obj ⟨Opposite.op a⟩) :=
  Cat.Hom.toNatIso
    ((F.mapComp e.inv.op.toLoc e.hom.op.toLoc).symm ≪≫
      F.map₂Iso (eqToIso (by
        simp only [← Quiver.Hom.comp_toLoc, ← op_comp,
          e.hom_inv_id, op_id, Quiver.Hom.id_toLoc])) ≪≫
      F.mapId ⟨Opposite.op a⟩)

/-- The round-trip hom exposes the composition comparison and the forward
identity comparison; the intervening transport records base cancellation. -/
theorem roundTripIso_hom_app {a b : J} (e : a ≅ b)
    (x : F.obj ⟨Opposite.op a⟩) :
    (roundTripIso F e).hom.app x =
      (F.mapComp e.inv.op.toLoc e.hom.op.toLoc).inv.toNatTrans.app x ≫
        eqToHom (by
          simp only [← Quiver.Hom.comp_toLoc, ← op_comp, e.hom_inv_id,
            op_id, Quiver.Hom.id_toLoc]) ≫
        (F.mapId ⟨Opposite.op a⟩).hom.toNatTrans.app x := by
  simp [roundTripIso, Cat.Hom.toNatIso, PrelaxFunctor.map₂_eqToHom]

/-- The round-trip inverse exposes η and the inverse composition comparison,
with the inverse transport induced by the same base cancellation. -/
theorem roundTripIso_inv_app {a b : J} (e : a ≅ b)
    (x : F.obj ⟨Opposite.op a⟩) :
    (roundTripIso F e).inv.app x =
      (F.mapId ⟨Opposite.op a⟩).inv.toNatTrans.app x ≫
        eqToHom (by
          simp only [← Quiver.Hom.comp_toLoc, ← op_comp, e.hom_inv_id,
            op_id, Quiver.Hom.id_toLoc]) ≫
        (F.mapComp e.inv.op.toLoc e.hom.op.toLoc).hom.toNatTrans.app x := by
  simp [roundTripIso, Cat.Hom.toNatIso, PrelaxFunctor.map₂_eqToHom]

/-- The actual inverse Cartesian arrow has the explicit κ/η round-trip state.
Inverse uniqueness uses the Cartesian isomorphism already obtained from mathlib. -/
theorem totalCartesianIso_inv_eq {a b : J} (e : a ≅ b)
    (y : F.obj ⟨Opposite.op b⟩) :
    (totalCartesianIso F e y).inv =
      ⟨e.inv, (roundTripIso F e.symm).inv.app y⟩ := by
  apply (cancel_mono (totalCartesianIso F e y).hom).1
  rw [(totalCartesianIso F e y).inv_hom_id]
  symm
  apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ e.inv_hom_id
  simp [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
    totalCartesianIso_hom, roundTripIso_inv_app, Category.assoc,
    ← Cat.Hom₂.comp_app]

/-- Reading the inverse Cartesian state retains exactly the dependent transport
from the canonical inverse base to the actual inverse's base component. -/
theorem totalCartesianIso_inv_state {a b : J} (e : a ≅ b)
    (y : F.obj ⟨Opposite.op b⟩) :
    totalState F (totalCartesianIso F e y).inv =
      (roundTripIso F e.symm).inv.app y ≫
        eqToHom (by
          rw [totalCartesianIso_inv_base]
          rfl) :=
  Pseudofunctor.CoGrothendieck.Hom.congr (totalCartesianIso_inv_eq F e y)

namespace TotalEndpointIso
variable {F} {X Y : TotalCategory F}

/-- The inverse total arrow is formed from the original inverse base and the
explicit round-trip state followed by the pulled-back inverse fiber comparison. -/
theorem toIso_inv_eq (e : TotalEndpointIso F X Y) :
    e.toIso.inv =
      ⟨e.theoryIso.inv, (roundTripIso F e.theoryIso.symm).inv.app Y.fiber ≫
        (F.map e.theoryIso.inv.op.toLoc).toFunctor.map e.stateIso.inv⟩ := by
  rw [toIso_inv, totalCartesianIso_inv_eq]
  apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by simp)
  simp [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
    Pseudofunctor.CoGrothendieck.ι, F.mapComp_id_left_inv_app,
    Bicategory.Strict.leftUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom,
    ← Functor.map_comp_assoc, ← Cat.Hom₂.comp_app]

/-- Setting 7.1's inverse-state formula uses θ at the target and pullback of
the original inverse state; the final cast records the dependent base readout. -/
theorem toIso_inv_state (e : TotalEndpointIso F X Y) :
    totalState F e.toIso.inv =
      ((roundTripIso F e.theoryIso.symm).inv.app Y.fiber ≫
        (F.map e.theoryIso.inv.op.toLoc).toFunctor.map e.stateIso.inv) ≫
        eqToHom (by rw [toIso_inv_base]) :=
  Pseudofunctor.CoGrothendieck.Hom.congr (toIso_inv_eq e)

end TotalEndpointIso
end SHIGURE.SemanticChanges
