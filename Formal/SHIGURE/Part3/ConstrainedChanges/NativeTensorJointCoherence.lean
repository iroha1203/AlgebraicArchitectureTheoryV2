import Formal.SHIGURE.Part3.ConstrainedChanges.NativeJointCoherence
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedCoefficientTransport

/-! # Actual tensor coefficient/context unit and tower

The original main UnitAt and CompAt equations generate the unit and tower for
the same chosen native context/scalar modification. The native scalar units and
compositors, all selected contexts and the arbitrary original index are retained.
-/

universe d hd u x
noncomputable section
namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport
open CategoryTheory SHIGURE.SemanticChanges CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section ActualTensorUnit
variable {K : Type d} [Category.{hd} K] {k : Type u} [CommRing k]
  {D : TensorTheory.ChosenInterpretations k K}
  (A : TensorTheory.ChosenIdentifications.{u,d,hd,x} D)

/-- The actual native rows and original unit data are passed once to the abstract comparison type. -/
def TensorNativeUnitResult
    {U V : TensorTheory.ChosenContextFamily A} (inside : U ≤ V)
    (R : CommAlgCat.{u} k) : Prop :=
  NativeUnitSquare
    (TensorTheory.chosenContextChange A inside R)
    (((TensorTheory.tensorRows k).reindex
      (TensorTheory.restrictedTheoryFunctor A V).op).change (𝟙 R))
    (((TensorTheory.tensorRows k).reindex
      (TensorTheory.restrictedTheoryFunctor A U).op).change (𝟙 R))
    ((TensorTheory.chosenFullCoefficientFamily A V).mapId ⟨R⟩)
    ((TensorTheory.chosenFullCoefficientFamily A U).mapId ⟨R⟩)
    (tensorContextScalarModification A inside (𝟙 R))

/-- Main UnitAt generates the existing native cell's whole unit square, retaining its nontrivial scalar unit. -/
theorem tensorContextNativeUnit
    {U V : TensorTheory.ChosenContextFamily A} (inside : U ≤ V)
    (R : CommAlgCat.{u} k) : TensorNativeUnitResult A inside R := by
  apply nativeUnitSquareOfComponents
  intro i
  have unitV := assembledUnitHom
    ((TensorTheory.tensorRows k).reindex (TensorTheory.restrictedTheoryFunctor A V).op)
    ((TensorTheory.tensorRows k).reindex_unitNatural
      (TensorTheory.restrictedTheoryFunctor A V).op TensorTheory.tensorUnitNatural)
    ((TensorTheory.tensorRows k).reindex_compNatural
      (TensorTheory.restrictedTheoryFunctor A V).op TensorTheory.tensorCompNatural) R i
  have unitU := assembledUnitHom
    ((TensorTheory.tensorRows k).reindex (TensorTheory.restrictedTheoryFunctor A U).op)
    ((TensorTheory.tensorRows k).reindex_unitNatural
      (TensorTheory.restrictedTheoryFunctor A U).op TensorTheory.tensorUnitNatural)
    ((TensorTheory.tensorRows k).reindex_compNatural
      (TensorTheory.restrictedTheoryFunctor A U).op TensorTheory.tensorCompNatural) R i
  have cell : (tensorContextScalarModification A inside (𝟙 R)).hom.as.app i =
      eqToHom (Cat.ext (TensorTheory.Context.coefficientSquare (inside i.as.unop) (𝟙 R))) := rfl
  have completed := catNativeUnitFromSquare
    ((TensorTheory.tensorRows k).pull R (TensorTheory.Context.between (inside i.as.unop)).arrow.op)
    (((TensorTheory.tensorRows k).coeff
      ((TensorTheory.restrictedTheoryFunctor A V).op.obj i.as)).map (𝟙 R).toLoc)
    (((TensorTheory.tensorRows k).coeff
      ((TensorTheory.restrictedTheoryFunctor A U).op.obj i.as)).map (𝟙 R).toLoc)
    (((TensorTheory.tensorRows k).coeff
      ((TensorTheory.restrictedTheoryFunctor A V).op.obj i.as)).mapId ⟨R⟩)
    (((TensorTheory.tensorRows k).coeff
      ((TensorTheory.restrictedTheoryFunctor A U).op.obj i.as)).mapId ⟨R⟩)
    ((TensorTheory.tensorRows k).square (𝟙 R)
      (TensorTheory.Context.between (inside i.as.unop)).arrow.op)
    (TensorTheory.chosenContext_scalarUnit A inside i.as.unop R)
  simpa only [NativeUnitComponent, unitV, unitU, cell,
    TensorTheory.chosenModels, Functor.toPseudoFunctor'_obj, Functor.comp_obj] using completed

end ActualTensorUnit

section ActualTensorTower
variable {K : Type d} [Category.{hd} K] {k : Type u} [CommRing k]
  {D : TensorTheory.ChosenInterpretations k K}
  (A : TensorTheory.ChosenIdentifications.{u,d,hd,x} D)

/-- Read the chosen native cell at a variable coefficient arrow before specializing it to a composite. -/
private theorem tensorContextScalarComponentEq
    {U V : TensorTheory.ChosenContextFamily A} (inside : U ≤ V)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) (i : LocallyDiscrete Kᵒᵖ) :
    (tensorContextScalarModification A inside f).hom.as.app i =
      eqToHom (Cat.ext (TensorTheory.Context.coefficientSquare (inside i.as.unop) f)) := rfl

/-- Fix the actual tensor tower data once before forming the whole native comparison type. -/
def TensorNativeTowerResult
    {U V : TensorTheory.ChosenContextFamily A} (inside : U ≤ V)
    {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T) : Prop :=
  NativeTowerSquare
    (TensorTheory.chosenContextChange A inside R)
    (TensorTheory.chosenContextChange A inside S)
    (TensorTheory.chosenContextChange A inside T)
    ((TensorTheory.chosenFullCoefficientFamily A V).map f.toLoc)
    ((TensorTheory.chosenFullCoefficientFamily A V).map g.toLoc)
    ((TensorTheory.chosenFullCoefficientFamily A V).map (f ≫ g).toLoc)
    ((TensorTheory.chosenFullCoefficientFamily A U).map f.toLoc)
    ((TensorTheory.chosenFullCoefficientFamily A U).map g.toLoc)
    ((TensorTheory.chosenFullCoefficientFamily A U).map (f ≫ g).toLoc)
    ((TensorTheory.chosenFullCoefficientFamily A V).mapComp f.toLoc g.toLoc).symm
    ((TensorTheory.chosenFullCoefficientFamily A U).mapComp f.toLoc g.toLoc).symm
    (tensorContextScalarModification A inside f)
    (tensorContextScalarModification A inside g)
    (tensorContextScalarModification A inside (f ≫ g))

/-- Main CompAt generates the native whole tower square with the actual inverse scalar compositors. -/
theorem tensorContextNativeTower
    {U V : TensorTheory.ChosenContextFamily A} (inside : U ≤ V)
    {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T) :
    TensorNativeTowerResult A inside f g := by
  apply nativeTowerSquareOfComponents
  intro i
  have towerV := assembledCompInvHom
    ((TensorTheory.tensorRows k).reindex (TensorTheory.restrictedTheoryFunctor A V).op)
    ((TensorTheory.tensorRows k).reindex_unitNatural
      (TensorTheory.restrictedTheoryFunctor A V).op TensorTheory.tensorUnitNatural)
    ((TensorTheory.tensorRows k).reindex_compNatural
      (TensorTheory.restrictedTheoryFunctor A V).op TensorTheory.tensorCompNatural) f g i
  have towerU := assembledCompInvHom
    ((TensorTheory.tensorRows k).reindex (TensorTheory.restrictedTheoryFunctor A U).op)
    ((TensorTheory.tensorRows k).reindex_unitNatural
      (TensorTheory.restrictedTheoryFunctor A U).op TensorTheory.tensorUnitNatural)
    ((TensorTheory.tensorRows k).reindex_compNatural
      (TensorTheory.restrictedTheoryFunctor A U).op TensorTheory.tensorCompNatural) f g i
  have cellF : (tensorContextScalarModification A inside f).hom.as.app i =
      eqToHom (Cat.ext (TensorTheory.Context.coefficientSquare (inside i.as.unop) f)) := rfl
  have cellG : (tensorContextScalarModification A inside g).hom.as.app i =
      eqToHom (Cat.ext (TensorTheory.Context.coefficientSquare (inside i.as.unop) g)) := rfl
  have cellFG := tensorContextScalarComponentEq A inside (f ≫ g) i
  have completed := catNativeTowerFromSquare
    ((TensorTheory.tensorRows k).pull R (TensorTheory.Context.between (inside i.as.unop)).arrow.op)
    ((TensorTheory.tensorRows k).pull S (TensorTheory.Context.between (inside i.as.unop)).arrow.op)
    ((TensorTheory.tensorRows k).pull T (TensorTheory.Context.between (inside i.as.unop)).arrow.op)
    (((TensorTheory.tensorRows k).coeff
      ((TensorTheory.restrictedTheoryFunctor A V).op.obj i.as)).map f.toLoc)
    (((TensorTheory.tensorRows k).coeff
      ((TensorTheory.restrictedTheoryFunctor A V).op.obj i.as)).map g.toLoc)
    (((TensorTheory.tensorRows k).coeff
      ((TensorTheory.restrictedTheoryFunctor A V).op.obj i.as)).map (f ≫ g).toLoc)
    (((TensorTheory.tensorRows k).coeff
      ((TensorTheory.restrictedTheoryFunctor A U).op.obj i.as)).map f.toLoc)
    (((TensorTheory.tensorRows k).coeff
      ((TensorTheory.restrictedTheoryFunctor A U).op.obj i.as)).map g.toLoc)
    (((TensorTheory.tensorRows k).coeff
      ((TensorTheory.restrictedTheoryFunctor A U).op.obj i.as)).map (f ≫ g).toLoc)
    ((TensorTheory.tensorRows k).square f (TensorTheory.Context.between (inside i.as.unop)).arrow.op)
    ((TensorTheory.tensorRows k).square g (TensorTheory.Context.between (inside i.as.unop)).arrow.op)
    ((TensorTheory.tensorRows k).square (f ≫ g)
      (TensorTheory.Context.between (inside i.as.unop)).arrow.op)
    (((TensorTheory.tensorRows k).coeff
      ((TensorTheory.restrictedTheoryFunctor A V).op.obj i.as)).mapComp f.toLoc g.toLoc)
    (((TensorTheory.tensorRows k).coeff
      ((TensorTheory.restrictedTheoryFunctor A U).op.obj i.as)).mapComp f.toLoc g.toLoc)
    ((TensorTheory.tensorRows k).comp_square f g
      (TensorTheory.Context.between (inside i.as.unop)).arrow.op)
    (TensorTheory.chosenContext_scalarComposition A inside i.as.unop f g)
  simpa only [NativeTowerComponent, towerV, towerU, cellF, cellG, cellFG,
    TensorTheory.chosenModels, Functor.toPseudoFunctor'_obj, Functor.comp_obj] using completed

end ActualTensorTower

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport
