import ScratchM1Ctx.WholeFiberRightHostV12
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! # One left join to the accepted shared whole right functor

The right target is the accepted wholeFiberRight constructor. There is no
actual map(inclusion.map H) versus map(H.val) comparison in this candidate.
All naturality proof construction remains in the generic functor helper.
Original raw-q restoration, whole right Iso composition, and consumers follow
only after this single left join has kernel acceptance.
-/

noncomputable section
namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained
open CategoryTheory Opposite TensorRealization
open scoped CategoryTheory.Pseudofunctor.StrongTrans
universe uJL vJL uJR vJR

/-- Generic naturality is proved before any native functor/model/H is supplied;
the actual call supplies only existing all-object/all-map readouts. -/
def wholeLeftReadoutIsoV13
    {C : Type uJL} [Category.{vJL} C] {D : Type uJR} [Category.{vJR} D]
    (L R : C ⥤ D) (objects : ∀ X, L.obj X = R.obj X)
    (maps : ∀ (X Y : C) (H : X ⟶ Y), HEq (L.map H) (R.map H)) : L ≅ R :=
  NatIso.ofComponents (fun X => eqToIso (objects X)) (by
    intro X Y H
    refine (comp_eqToHom_iff (objects Y) _ _).2 ?_
    simpa only [Category.assoc] using
      (conj_eqToHom_iff_heq (L.map H) (R.map H) (objects X) (objects Y)).2 (maps X Y H))

universe u j h x

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  {A : ChosenInterpretations k J} (ident : ChosenIdentifications.{u,j,h,x} A)
  (U : ChosenContextFamily ident)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((A.rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i)) (B := A.presentation i)
      (names i) (names i) (U.val i)) (U.val l))
  (R : CommAlgCat.{u} k) (data : TensorStructure R K)

/-- The original all-fixed-model context functor followed by direct forgetting
joins the accepted native right producer, on the full original source category. -/
def contextWholeLeftJoinV13 :
    (contextRestriction ident U names (@kept) (@trees) R data) ⋙ (contextForgetTotalV1 ident U names (@kept) (@trees) R data) ≅
      contextWholeFiberRightV12 ident U names (@kept) R data :=
  wholeLeftReadoutIsoV13
    ((contextRestriction ident U names (@kept) (@trees) R data) ⋙ (contextForgetTotalV1 ident U names (@kept) (@trees) R data))
    (contextWholeFiberRightV12 ident U names (@kept) R data)
    (fun X => (contextForgetObject_readoutV1 ident U names (@kept) (@trees) R data
      ((contextRestriction ident U names (@kept) (@trees) R data).obj X)).symm.trans
        (contextRestriction_obj ident U names (@kept) (@trees) R data X))
    (fun _ _ H => heq_of_eq (contextForgetTotal_native_mapV2 ident U names (@kept) (@trees) R data H))

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
