import Formal.SHIGURE.Part3.ConstrainedChanges.NativeJointCoherence
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedContextTransport

/-! # Actual copying coefficient/context unit and tower

The original native comparisons generate the same chosen context/scalar cell's
unit and tower. All original model arrows, indices and parameter boundaries are retained.
-/

universe d hd c hc u x b hb
noncomputable section
namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport
open CategoryTheory SHIGURE.SemanticChanges CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section ActualCopyingUnit
variable {K : Type d} [Category.{hd} K]
  (C : SetTheory.ChosenInterpretations.{u,d,hd,x} K)

/-- Read the chosen native cell through mathlib's generic isoMk component theorem, before specializing the coefficient arrow. -/
private theorem copyingContextScalarComponentEq
    {U V : C.ClosedContextFamily} (inside : U ≤ V)
    {R S : AlgebraicGeometry.Scheme.{u}ᵒᵖ} (f : R ⟶ S) (i : LocallyDiscrete Kᵒᵖ) :
    (copyingContextScalarModification C inside f).hom.as.app i =
      eqToHom (copyingContextScalarComponent C inside f i) := by
  exact Pseudofunctor.StrongTrans.isoMk_hom_as_app
    (η := C.copyingContextChange inside R ≫ (C.copyingContextRows U).change f)
    (θ := (C.copyingContextRows V).change f ≫ C.copyingContextChange inside S)
    (fun m => eqToIso (copyingContextScalarComponent C inside f m))
    (fun {_ _} h => (copyingContextScalarModification C inside f).hom.as.naturality h) i

/-- The actual native rows and original unit data are passed once to the abstract comparison type. -/
def CopyingNativeUnitResult
    {U V : C.ClosedContextFamily} (inside : U ≤ V)
    (R : AlgebraicGeometry.Scheme.{u}ᵒᵖ) : Prop :=
  NativeUnitSquare
    (C.copyingContextChange inside R)
    (((CopyingTheory.copyingRows).reindex
      (C.restrictedTheoryFunctor V.val V.property).op).change (𝟙 R))
    (((CopyingTheory.copyingRows).reindex
      (C.restrictedTheoryFunctor U.val U.property).op).change (𝟙 R))
    ((C.copyingContextFamily V).mapId ⟨R⟩)
    ((C.copyingContextFamily U).mapId ⟨R⟩)
    (copyingContextScalarModification C inside (𝟙 R))

/-- Main UnitAt generates the existing native cell's whole unit square, retaining its nontrivial scalar unit. -/
theorem copyingContextNativeUnit
    {U V : C.ClosedContextFamily} (inside : U ≤ V)
    (R : AlgebraicGeometry.Scheme.{u}ᵒᵖ) : CopyingNativeUnitResult C inside R := by
  apply nativeUnitSquareOfComponents
  intro i
  have unitV := assembledUnitHom
    ((CopyingTheory.copyingRows).reindex (C.restrictedTheoryFunctor V.val V.property).op)
    ((CopyingTheory.copyingRows).reindex_unitNatural
      (C.restrictedTheoryFunctor V.val V.property).op CopyingTheory.copyingUnitNatural)
    ((CopyingTheory.copyingRows).reindex_compNatural
      (C.restrictedTheoryFunctor V.val V.property).op CopyingTheory.copyingCompNatural) R i
  have unitU := assembledUnitHom
    ((CopyingTheory.copyingRows).reindex (C.restrictedTheoryFunctor U.val U.property).op)
    ((CopyingTheory.copyingRows).reindex_unitNatural
      (C.restrictedTheoryFunctor U.val U.property).op CopyingTheory.copyingUnitNatural)
    ((CopyingTheory.copyingRows).reindex_compNatural
      (C.restrictedTheoryFunctor U.val U.property).op CopyingTheory.copyingCompNatural) R i
  have cell := copyingContextScalarComponentEq C inside (𝟙 R) i
  have completed := catNativeUnitFromSquare
    ((CopyingTheory.copyingRows).pull R (Theory.ofInterpretation (SetTheory.contextInterpretation (inside i.as.unop))).op)
    (((CopyingTheory.copyingRows).coeff
      ((C.restrictedTheoryFunctor V.val V.property).op.obj i.as)).map (𝟙 R).toLoc)
    (((CopyingTheory.copyingRows).coeff
      ((C.restrictedTheoryFunctor U.val U.property).op.obj i.as)).map (𝟙 R).toLoc)
    (((CopyingTheory.copyingRows).coeff
      ((C.restrictedTheoryFunctor V.val V.property).op.obj i.as)).mapId ⟨R⟩)
    (((CopyingTheory.copyingRows).coeff
      ((C.restrictedTheoryFunctor U.val U.property).op.obj i.as)).mapId ⟨R⟩)
    ((CopyingTheory.copyingRows).square (𝟙 R)
      (Theory.ofInterpretation (SetTheory.contextInterpretation (inside i.as.unop))).op)
    (C.copyingContext_coefficientUnit inside i.as.unop R)
  simpa only [NativeUnitComponent, unitV, unitU, cell,
    SetTheory.ChosenInterpretations.copyingModels, Functor.toPseudoFunctor'_obj, Functor.comp_obj] using completed

end ActualCopyingUnit

section ActualCopyingTower
variable {K : Type d} [Category.{hd} K]
  (C : SetTheory.ChosenInterpretations.{u,d,hd,x} K)

/-- Fix the actual copying tower data once before forming the whole native comparison type. -/
def CopyingNativeTowerResult
    {U V : C.ClosedContextFamily} (inside : U ≤ V)
    {R S T : AlgebraicGeometry.Scheme.{u}ᵒᵖ} (f : R ⟶ S) (g : S ⟶ T) : Prop :=
  NativeTowerSquare
    (C.copyingContextChange inside R)
    (C.copyingContextChange inside S)
    (C.copyingContextChange inside T)
    ((C.copyingContextFamily V).map f.toLoc)
    ((C.copyingContextFamily V).map g.toLoc)
    ((C.copyingContextFamily V).map (f ≫ g).toLoc)
    ((C.copyingContextFamily U).map f.toLoc)
    ((C.copyingContextFamily U).map g.toLoc)
    ((C.copyingContextFamily U).map (f ≫ g).toLoc)
    ((C.copyingContextFamily V).mapComp f.toLoc g.toLoc).symm
    ((C.copyingContextFamily U).mapComp f.toLoc g.toLoc).symm
    (copyingContextScalarModification C inside f)
    (copyingContextScalarModification C inside g)
    (copyingContextScalarModification C inside (f ≫ g))

/-- Main CompAt generates the native whole tower square with the actual inverse scalar compositors. -/
theorem copyingContextNativeTower
    {U V : C.ClosedContextFamily} (inside : U ≤ V)
    {R S T : AlgebraicGeometry.Scheme.{u}ᵒᵖ} (f : R ⟶ S) (g : S ⟶ T) :
    CopyingNativeTowerResult C inside f g := by
  apply nativeTowerSquareOfComponents
  intro i
  have towerV := assembledCompInvHom
    ((CopyingTheory.copyingRows).reindex (C.restrictedTheoryFunctor V.val V.property).op)
    ((CopyingTheory.copyingRows).reindex_unitNatural
      (C.restrictedTheoryFunctor V.val V.property).op CopyingTheory.copyingUnitNatural)
    ((CopyingTheory.copyingRows).reindex_compNatural
      (C.restrictedTheoryFunctor V.val V.property).op CopyingTheory.copyingCompNatural) f g i
  have towerU := assembledCompInvHom
    ((CopyingTheory.copyingRows).reindex (C.restrictedTheoryFunctor U.val U.property).op)
    ((CopyingTheory.copyingRows).reindex_unitNatural
      (C.restrictedTheoryFunctor U.val U.property).op CopyingTheory.copyingUnitNatural)
    ((CopyingTheory.copyingRows).reindex_compNatural
      (C.restrictedTheoryFunctor U.val U.property).op CopyingTheory.copyingCompNatural) f g i
  have cellF := copyingContextScalarComponentEq C inside f i
  have cellG := copyingContextScalarComponentEq C inside g i
  have cellFG := copyingContextScalarComponentEq C inside (f ≫ g) i
  have completed := catNativeTowerFromSquare
    ((CopyingTheory.copyingRows).pull R (Theory.ofInterpretation (SetTheory.contextInterpretation (inside i.as.unop))).op)
    ((CopyingTheory.copyingRows).pull S (Theory.ofInterpretation (SetTheory.contextInterpretation (inside i.as.unop))).op)
    ((CopyingTheory.copyingRows).pull T (Theory.ofInterpretation (SetTheory.contextInterpretation (inside i.as.unop))).op)
    (((CopyingTheory.copyingRows).coeff
      ((C.restrictedTheoryFunctor V.val V.property).op.obj i.as)).map f.toLoc)
    (((CopyingTheory.copyingRows).coeff
      ((C.restrictedTheoryFunctor V.val V.property).op.obj i.as)).map g.toLoc)
    (((CopyingTheory.copyingRows).coeff
      ((C.restrictedTheoryFunctor V.val V.property).op.obj i.as)).map (f ≫ g).toLoc)
    (((CopyingTheory.copyingRows).coeff
      ((C.restrictedTheoryFunctor U.val U.property).op.obj i.as)).map f.toLoc)
    (((CopyingTheory.copyingRows).coeff
      ((C.restrictedTheoryFunctor U.val U.property).op.obj i.as)).map g.toLoc)
    (((CopyingTheory.copyingRows).coeff
      ((C.restrictedTheoryFunctor U.val U.property).op.obj i.as)).map (f ≫ g).toLoc)
    ((CopyingTheory.copyingRows).square f (Theory.ofInterpretation (SetTheory.contextInterpretation (inside i.as.unop))).op)
    ((CopyingTheory.copyingRows).square g (Theory.ofInterpretation (SetTheory.contextInterpretation (inside i.as.unop))).op)
    ((CopyingTheory.copyingRows).square (f ≫ g)
      (Theory.ofInterpretation (SetTheory.contextInterpretation (inside i.as.unop))).op)
    (((CopyingTheory.copyingRows).coeff
      ((C.restrictedTheoryFunctor V.val V.property).op.obj i.as)).mapComp f.toLoc g.toLoc)
    (((CopyingTheory.copyingRows).coeff
      ((C.restrictedTheoryFunctor U.val U.property).op.obj i.as)).mapComp f.toLoc g.toLoc)
    ((CopyingTheory.copyingRows).comp_square f g
      (Theory.ofInterpretation (SetTheory.contextInterpretation (inside i.as.unop))).op)
    (C.copyingContext_coefficientComposition inside i.as.unop f g)
  simpa only [NativeTowerComponent, towerV, towerU, cellF, cellG, cellFG,
    SetTheory.ChosenInterpretations.copyingModels, Functor.toPseudoFunctor'_obj, Functor.comp_obj] using completed

end ActualCopyingTower

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport
