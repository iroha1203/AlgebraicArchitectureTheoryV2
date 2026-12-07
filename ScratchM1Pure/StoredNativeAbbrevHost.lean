import ScratchM1Pure.RowBridgeHost

/-! # Same-interchange native row readback

Experimental external consumer of the checked host; not production. The
explicit category equalities come from existing native fiber readouts. No
completed native comparison, naturality square, or certificate is an input.
-/

universe u j h
noncomputable section
open CategoryTheory

namespace SHIGURE.SemanticChanges.NativeFixedReduct
open CategoryTheory
universe carrier homLevel

/-- An explicit row-category equality reads the same whole isomorphism's
component in the native category. Both category instances are variables here;
no native model or assembled family is unfolded. -/
private theorem mapped_same_iso_component_native
    (C D : Cat.{homLevel,carrier})
    (CN DN : Type carrier) [Category.{homLevel} CN] [Category.{homLevel} DN]
    (sourceEq : C = Cat.of CN) (targetEq : D = Cat.of DN)
    {F G : C ⥤ D} {FN GN : CN ⥤ DN}
    (η : F ≅ G) (θ : FN ≅ GN)
    (leftFunctor : HEq F FN) (rightFunctor : HEq G GN) (sameIso : HEq η θ)
    (X : C) (Y : CN) (sameObject : HEq X Y) :
    HEq ((eqToHom targetEq).toFunctor.map (η.hom.app X)) (θ.hom.app Y) := by
  cases sourceEq
  cases targetEq
  have hF : F = FN := eq_of_heq leftFunctor
  cases hF
  have hG : G = GN := eq_of_heq rightFunctor
  cases hG
  have hIso : η = θ := eq_of_heq sameIso
  cases hIso
  have hX : X = Y := eq_of_heq sameObject
  cases hX
  rfl

end SHIGURE.SemanticChanges.NativeFixedReduct

namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained
open CategoryTheory CategoryTheory.Bicategory Opposite TensorRealization
open scoped CategoryTheory.Pseudofunctor.StrongTrans
universe x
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

section Coefficients
variable {R S : CommAlgCat.{u} k} (b : R ⟶ S) (data : TensorStructure R K)

/-- The one actual whole coefficient interchange, retained as row data. -/
abbrev sharedStoredInterchange {i l : J} (f : i ⟶ l) :=
  (chosenFullCoefficientFamily ident U).interchange b f

/-- The same interchange value, with its native whole-functor source and target
spelled out before taking a component. No different comparison is constructed. -/
abbrev sharedNativeInterchange {i l : J} (f : i ⟶ l) :
    modelPullback (restrictedInterpretation (A.rep f) (U.val i) (U.val l) (U.property.1.representative f)) R ⋙ TensorTheory.coefficientChange (U.val i).selected b ≅
      TensorTheory.coefficientChange (U.val l).selected b ⋙ modelPullback (restrictedInterpretation (A.rep f) (U.val i) (U.val l) (U.property.1.representative f)) S :=
  sharedStoredInterchange (ident := ident) (U := U) (b := b) f

/-- Explicit category transport of the stored component is the native
projection of that very same original whole interchange. -/
theorem mapped_stored_interchange_native {i l : J} (f : i ⟶ l)
    (Y : Models ident U names R data l) :
    HEq
      ((eqToHom (chosenFullCoefficientFamily_fiber ident U S i)).toFunctor.map
        ((sharedStoredInterchange (ident := ident) (U := U) (b := b) f).hom.app Y.val))
      ((sharedNativeInterchange (ident := ident) (U := U) (b := b) f).hom.app Y.val) := by
  have leftFunctor := heq_of_eq (congrArg₂
    (fun (P : (chosenFullCoefficientFamily ident U).fiber R l ⥤ (chosenFullCoefficientFamily ident U).fiber R i)
      (M : (chosenFullCoefficientFamily ident U).fiber R i ⥤ (chosenFullCoefficientFamily ident U).fiber S i) => P ⋙ M)
    (chosenFullCoefficientFamily_theoryPullback ident U R f)
    (chosenFullCoefficientFamily_change ident U b i))
  have rightFunctor := heq_of_eq (congrArg₂
    (fun (M : (chosenFullCoefficientFamily ident U).fiber R l ⥤ (chosenFullCoefficientFamily ident U).fiber S l)
      (P : (chosenFullCoefficientFamily ident U).fiber S l ⥤ (chosenFullCoefficientFamily ident U).fiber S i) => M ⋙ P)
    (chosenFullCoefficientFamily_change ident U b l)
    (chosenFullCoefficientFamily_theoryPullback ident U S f))
  exact NativeFixedReduct.mapped_same_iso_component_native
    ((chosenFullCoefficientFamily ident U).fiber R l) ((chosenFullCoefficientFamily ident U).fiber S i)
    (TensorTheory.Models (U.val l).selected R) (TensorTheory.Models (U.val i).selected S)
    (chosenFullCoefficientFamily_fiber ident U R l)
    (chosenFullCoefficientFamily_fiber ident U S i)
    (sharedStoredInterchange (ident := ident) (U := U) (b := b) f) (sharedNativeInterchange (ident := ident) (U := U) (b := b) f)
    leftFunctor rightFunctor (by rfl) Y.val Y.val (by rfl)

end Coefficients
end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
