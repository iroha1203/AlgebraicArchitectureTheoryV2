import ScratchM1Ctx.DirectForgetHostV2
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! # Whole generic strict-fiber right functor

The original right composition is generated as a whole functor before any
native W/p/model/H is substituted. Actual application supplies W, p, and the
same fixed data only. No actual map(H.val) versus map(inclusion.map H) readout
is formed. This is a private representation of the same original right functor,
with a whole natural isomorphism back to the required public expression.
-/

noncomputable section
namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained
open CategoryTheory Opposite TensorRealization
open scoped CategoryTheory.Pseudofunctor.StrongTrans
universe uWC vWC uWB vWB uWD vWD

/-- The direct strict-fiber right functor is generated with all categories,
W, p, fixed data, native objects, and native arrows still free variables. -/
def wholeFiberRightV12
    {C : Type uWC} [Category.{vWC} C]
    {B : Type uWB} [Category.{vWB} B]
    {D : Type uWD} [Category.{vWD} D]
    (W : C ⥤ D) (p : C ⥤ B) (s : B) : p.Fiber s ⥤ D where
  obj X := W.obj X.val
  map H := W.map H.val
  map_id X := W.map_id X.val
  map_comp H K := W.map_comp H.val K.val

/-- Before native substitution, the whole functor is exactly the original
strict-fiber inclusion followed by W, including every map and functor law. -/
theorem wholeFiberRight_eqV12
    {C : Type uWC} [Category.{vWC} C]
    {B : Type uWB} [Category.{vWB} B]
    {D : Type uWD} [Category.{vWD} D]
    (W : C ⥤ D) (p : C ⥤ B) (s : B) :
    wholeFiberRightV12 W p s = (Functor.Fiber.fiberInclusion : p.Fiber s ⥤ C) ⋙ W := rfl

/-- The whole equality supplies the original right composition's natural
isomorphism before any actual native arrow is instantiated. -/
def wholeFiberRight_isoV12
    {C : Type uWC} [Category.{vWC} C]
    {B : Type uWB} [Category.{vWB} B]
    {D : Type uWD} [Category.{vWD} D]
    (W : C ⥤ D) (p : C ⥤ B) (s : B) :
    wholeFiberRightV12 W p s ≅ (Functor.Fiber.fiberInclusion : p.Fiber s ⥤ C) ⋙ W :=
  eqToIso (wholeFiberRight_eqV12 W p s)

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

/-- The actual original native right functor is one generic application;
its source remains the original whole fixed fiber and every raw H is retained. -/
def contextWholeFiberRightV12 :=
  wholeFiberRightV12 (nativeTotalRestriction ident U R)
    (fixedTotalReduct A.theoryFunctor names
      (@ChosenInterpretations.rep k ‹CommRing k› J ‹Category.{h} J› A)
      (@original_rep_eq k ‹CommRing k› J ‹Category.{h} J› A) (@kept) R) data

/-- The actual right producer returns to the original required composition by
one already generic whole-isomorphism application, with no actual H comparison. -/
def contextWholeFiberRight_isoV12 :
    contextWholeFiberRightV12 ident U names (@kept) R data ≅
      (Functor.Fiber.fiberInclusion : FixedTotal A.theoryFunctor names
        (@ChosenInterpretations.rep k ‹CommRing k› J ‹Category.{h} J› A)
        (@original_rep_eq k ‹CommRing k› J ‹Category.{h} J› A) (@kept) R data ⥤
        TotalCategory (mixedSemantics A.theoryFunctor R)) ⋙ (nativeTotalRestriction ident U R) :=
  wholeFiberRight_isoV12 (nativeTotalRestriction ident U R)
    (fixedTotalReduct A.theoryFunctor names
      (@ChosenInterpretations.rep k ‹CommRing k› J ‹Category.{h} J› A)
      (@original_rep_eq k ‹CommRing k› J ‹Category.{h} J› A) (@kept) R) data

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
