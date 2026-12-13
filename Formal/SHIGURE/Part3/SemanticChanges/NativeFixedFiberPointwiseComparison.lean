import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorTotalConsumers

/-! # Pointwise comparisons in an original categorical fiber -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained
open CategoryTheory

/-- Turning an equality of bundled functors into an isomorphism commutes with unbundling. -/
theorem cat_eqToNatIso {C D : Cat} {F G : C ⟶ D} (e : F = G) :
    Cat.Hom.toNatIso (eqToIso e) = eqToIso (congrArg Cat.Hom.toFunctor e) :=
  TheoryRows.natIso_transport e

/-- Equality of the underlying models gives a comparison in their original fixed fiber. -/
private def fiberObjectTransport {C D : Type*} [Category C] [Category D]
    {q : C ⥤ D} {d : D} {X Y : q.Fiber d} (point : X.val = Y.val) : X ≅ Y :=
  NativeFixedReduct.fiberIso q (eqToIso point) (by
    change q.map (eqToHom point) ≫ eqToHom Y.property = eqToHom X.property
    rw [eqToHom_map, eqToHom_trans])

/-- A functor transport at a point is transport along the corresponding object equality. -/
theorem eqToIso_hom_app_eqToHom {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (e : F = G) (X : C) :
    (eqToIso e).hom.app X = eqToHom (Functor.congr_obj e X) := by
  cases e
  rfl

/-- All proofs of the same underlying object equality yield the original fixed transport. -/
private theorem fiberObjectTransport_eqToIso {C D : Type*} [Category C] [Category D]
    {q : C ⥤ D} {d : D} {X Y : q.Fiber d} (fixed : X = Y) (point : X.val = Y.val) :
    fiberObjectTransport point = eqToIso fixed := by
  cases fixed
  have same : point = rfl := Subsingleton.elim _ _
  cases same
  apply Iso.ext
  rfl

/-- For equal functors into a fixed fiber, identify pointwise transport with the natural comparison
component used in Setting 7.1. -/
private theorem fiberObjectTransport_hom_app {C D B : Type*}
    [Category C] [Category D] [Category B] {q : D ⥤ B} {d : B}
    {F G : C ⥤ q.Fiber d} (fixed : F = G) (X : C)
    (point : (F.obj X).val = (G.obj X).val) :
    (fiberObjectTransport point).hom = (eqToIso fixed).hom.app X :=
  (congrArg Iso.hom (fiberObjectTransport_eqToIso (Functor.congr_obj fixed X) point)).trans
    (eqToIso_hom_app_eqToHom fixed X).symm

/-- The same comparison can be formed using the specified native object equality at each point. -/
def fiberPointwiseComparison {C D B : Type*} [Category C] [Category D] [Category B]
    {q : D ⥤ B} {d : B} {F G : C ⥤ q.Fiber d} (fixed : F = G)
    (point : ∀ X, (F.obj X).val = (G.obj X).val) : F ≅ G :=
  NatIso.ofComponents (fun X => fiberObjectTransport (point X)) (by
    intro X Y h
    rw [fiberObjectTransport_hom_app fixed X, fiberObjectTransport_hom_app fixed Y]
    exact (eqToIso fixed).hom.naturality h)

/-- The fixed-row equality computes the same comparison as the native point construction. -/
theorem fiberPointwiseComparison_eqToIso {C D B : Type*} [Category C] [Category D] [Category B]
    {q : D ⥤ B} {d : B} {F G : C ⥤ q.Fiber d} (fixed : F = G)
    (point : ∀ X, (F.obj X).val = (G.obj X).val) :
    fiberPointwiseComparison fixed point = eqToIso fixed := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  exact fiberObjectTransport_hom_app fixed X (point X)

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
