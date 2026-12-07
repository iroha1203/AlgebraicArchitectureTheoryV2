import Formal.SHIGURE.Part3.ConstrainedChanges.NativeJointCoherence
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedContextTransport

/-! # Actual specified coefficient/context unit and tower

The original native comparisons generate the same chosen context/scalar cell's
unit and tower. All original model arrows, indices and parameter boundaries are retained.
-/

universe d hd c hc u x b hb
noncomputable section
namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport
open CategoryTheory SHIGURE.SemanticChanges CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section ActualSpecifiedUnit
variable {K : Type d} [Category.{hd} K] {k : Type u} [CommRing k]
  (C : TensorTheory.Specified.ChosenContextInterpretations.{u,d,hd,x} k K)

/-- The actual native rows and original unit data are passed once to the abstract comparison type. -/
def SpecifiedNativeUnitResult
    {U V : C.ContextFamily} (inside : U ≤ V)
    (R : CommAlgCat.{u} k) : Prop :=
  NativeUnitSquare
    (TensorTheory.Specified.chosenContextChange C inside R)
    (((TensorTheory.Specified.tensorRows k).reindex
      (TensorTheory.Specified.restrictedTheoryFunctor C V).op).change (𝟙 R))
    (((TensorTheory.Specified.tensorRows k).reindex
      (TensorTheory.Specified.restrictedTheoryFunctor C U).op).change (𝟙 R))
    ((TensorTheory.Specified.chosenFullCoefficientFamily C V).mapId ⟨R⟩)
    ((TensorTheory.Specified.chosenFullCoefficientFamily C U).mapId ⟨R⟩)
    (specifiedContextScalarModification C inside (𝟙 R))

/-- Main UnitAt generates the existing native cell's whole unit square, retaining its nontrivial scalar unit. -/
theorem specifiedContextNativeUnit
    {U V : C.ContextFamily} (inside : U ≤ V)
    (R : CommAlgCat.{u} k) : SpecifiedNativeUnitResult C inside R := by
  apply nativeUnitSquareOfComponents
  intro i
  have unitV := assembledUnitHom
    ((TensorTheory.Specified.tensorRows k).reindex (TensorTheory.Specified.restrictedTheoryFunctor C V).op)
    ((TensorTheory.Specified.tensorRows k).reindex_unitNatural
      (TensorTheory.Specified.restrictedTheoryFunctor C V).op TensorTheory.Specified.tensorUnitNatural)
    ((TensorTheory.Specified.tensorRows k).reindex_compNatural
      (TensorTheory.Specified.restrictedTheoryFunctor C V).op TensorTheory.Specified.tensorCompNatural) R i
  have unitU := assembledUnitHom
    ((TensorTheory.Specified.tensorRows k).reindex (TensorTheory.Specified.restrictedTheoryFunctor C U).op)
    ((TensorTheory.Specified.tensorRows k).reindex_unitNatural
      (TensorTheory.Specified.restrictedTheoryFunctor C U).op TensorTheory.Specified.tensorUnitNatural)
    ((TensorTheory.Specified.tensorRows k).reindex_compNatural
      (TensorTheory.Specified.restrictedTheoryFunctor C U).op TensorTheory.Specified.tensorCompNatural) R i
  have cell : (specifiedContextScalarModification C inside (𝟙 R)).hom.as.app i =
      eqToHom (Cat.ext (TensorTheory.Specified.Context.coefficientSquare (inside i.as.unop) (𝟙 R))) := rfl
  have completed := catNativeUnitFromSquare
    ((TensorTheory.Specified.tensorRows k).pull R (TensorTheory.Specified.Context.between (inside i.as.unop)).arrow.op)
    (((TensorTheory.Specified.tensorRows k).coeff
      ((TensorTheory.Specified.restrictedTheoryFunctor C V).op.obj i.as)).map (𝟙 R).toLoc)
    (((TensorTheory.Specified.tensorRows k).coeff
      ((TensorTheory.Specified.restrictedTheoryFunctor C U).op.obj i.as)).map (𝟙 R).toLoc)
    (((TensorTheory.Specified.tensorRows k).coeff
      ((TensorTheory.Specified.restrictedTheoryFunctor C V).op.obj i.as)).mapId ⟨R⟩)
    (((TensorTheory.Specified.tensorRows k).coeff
      ((TensorTheory.Specified.restrictedTheoryFunctor C U).op.obj i.as)).mapId ⟨R⟩)
    ((TensorTheory.Specified.tensorRows k).square (𝟙 R)
      (TensorTheory.Specified.Context.between (inside i.as.unop)).arrow.op)
    (TensorTheory.Specified.chosenContext_scalarUnit C inside i.as.unop R)
  simpa only [NativeUnitComponent, unitV, unitU, cell,
    TensorTheory.Specified.chosenModels, Functor.toPseudoFunctor'_obj, Functor.comp_obj] using completed

end ActualSpecifiedUnit

section ActualSpecifiedTower
variable {K : Type d} [Category.{hd} K] {k : Type u} [CommRing k]
  (C : TensorTheory.Specified.ChosenContextInterpretations.{u,d,hd,x} k K)

/-- Read the chosen native cell at a variable coefficient arrow before specializing it to a composite. -/
private theorem specifiedContextScalarComponentEq
    {U V : C.ContextFamily} (inside : U ≤ V)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) (i : LocallyDiscrete Kᵒᵖ) :
    (specifiedContextScalarModification C inside f).hom.as.app i =
      eqToHom (Cat.ext (TensorTheory.Specified.Context.coefficientSquare (inside i.as.unop) f)) := rfl

/-- Fix the actual specified-domain tower data once before forming the whole native comparison type. -/
def SpecifiedNativeTowerResult
    {U V : C.ContextFamily} (inside : U ≤ V)
    {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T) : Prop :=
  NativeTowerSquare
    (TensorTheory.Specified.chosenContextChange C inside R)
    (TensorTheory.Specified.chosenContextChange C inside S)
    (TensorTheory.Specified.chosenContextChange C inside T)
    ((TensorTheory.Specified.chosenFullCoefficientFamily C V).map f.toLoc)
    ((TensorTheory.Specified.chosenFullCoefficientFamily C V).map g.toLoc)
    ((TensorTheory.Specified.chosenFullCoefficientFamily C V).map (f ≫ g).toLoc)
    ((TensorTheory.Specified.chosenFullCoefficientFamily C U).map f.toLoc)
    ((TensorTheory.Specified.chosenFullCoefficientFamily C U).map g.toLoc)
    ((TensorTheory.Specified.chosenFullCoefficientFamily C U).map (f ≫ g).toLoc)
    ((TensorTheory.Specified.chosenFullCoefficientFamily C V).mapComp f.toLoc g.toLoc).symm
    ((TensorTheory.Specified.chosenFullCoefficientFamily C U).mapComp f.toLoc g.toLoc).symm
    (specifiedContextScalarModification C inside f)
    (specifiedContextScalarModification C inside g)
    (specifiedContextScalarModification C inside (f ≫ g))

/-- Main CompAt generates the native whole tower square with the actual inverse scalar compositors. -/
theorem specifiedContextNativeTower
    {U V : C.ContextFamily} (inside : U ≤ V)
    {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T) :
    SpecifiedNativeTowerResult C inside f g := by
  apply nativeTowerSquareOfComponents
  intro i
  have towerV := assembledCompInvHom
    ((TensorTheory.Specified.tensorRows k).reindex (TensorTheory.Specified.restrictedTheoryFunctor C V).op)
    ((TensorTheory.Specified.tensorRows k).reindex_unitNatural
      (TensorTheory.Specified.restrictedTheoryFunctor C V).op TensorTheory.Specified.tensorUnitNatural)
    ((TensorTheory.Specified.tensorRows k).reindex_compNatural
      (TensorTheory.Specified.restrictedTheoryFunctor C V).op TensorTheory.Specified.tensorCompNatural) f g i
  have towerU := assembledCompInvHom
    ((TensorTheory.Specified.tensorRows k).reindex (TensorTheory.Specified.restrictedTheoryFunctor C U).op)
    ((TensorTheory.Specified.tensorRows k).reindex_unitNatural
      (TensorTheory.Specified.restrictedTheoryFunctor C U).op TensorTheory.Specified.tensorUnitNatural)
    ((TensorTheory.Specified.tensorRows k).reindex_compNatural
      (TensorTheory.Specified.restrictedTheoryFunctor C U).op TensorTheory.Specified.tensorCompNatural) f g i
  have cellF := specifiedContextScalarComponentEq C inside f i
  have cellG := specifiedContextScalarComponentEq C inside g i
  have cellFG := specifiedContextScalarComponentEq C inside (f ≫ g) i
  have completed := catNativeTowerFromSquare
    ((TensorTheory.Specified.tensorRows k).pull R (TensorTheory.Specified.Context.between (inside i.as.unop)).arrow.op)
    ((TensorTheory.Specified.tensorRows k).pull S (TensorTheory.Specified.Context.between (inside i.as.unop)).arrow.op)
    ((TensorTheory.Specified.tensorRows k).pull T (TensorTheory.Specified.Context.between (inside i.as.unop)).arrow.op)
    (((TensorTheory.Specified.tensorRows k).coeff
      ((TensorTheory.Specified.restrictedTheoryFunctor C V).op.obj i.as)).map f.toLoc)
    (((TensorTheory.Specified.tensorRows k).coeff
      ((TensorTheory.Specified.restrictedTheoryFunctor C V).op.obj i.as)).map g.toLoc)
    (((TensorTheory.Specified.tensorRows k).coeff
      ((TensorTheory.Specified.restrictedTheoryFunctor C V).op.obj i.as)).map (f ≫ g).toLoc)
    (((TensorTheory.Specified.tensorRows k).coeff
      ((TensorTheory.Specified.restrictedTheoryFunctor C U).op.obj i.as)).map f.toLoc)
    (((TensorTheory.Specified.tensorRows k).coeff
      ((TensorTheory.Specified.restrictedTheoryFunctor C U).op.obj i.as)).map g.toLoc)
    (((TensorTheory.Specified.tensorRows k).coeff
      ((TensorTheory.Specified.restrictedTheoryFunctor C U).op.obj i.as)).map (f ≫ g).toLoc)
    ((TensorTheory.Specified.tensorRows k).square f (TensorTheory.Specified.Context.between (inside i.as.unop)).arrow.op)
    ((TensorTheory.Specified.tensorRows k).square g (TensorTheory.Specified.Context.between (inside i.as.unop)).arrow.op)
    ((TensorTheory.Specified.tensorRows k).square (f ≫ g)
      (TensorTheory.Specified.Context.between (inside i.as.unop)).arrow.op)
    (((TensorTheory.Specified.tensorRows k).coeff
      ((TensorTheory.Specified.restrictedTheoryFunctor C V).op.obj i.as)).mapComp f.toLoc g.toLoc)
    (((TensorTheory.Specified.tensorRows k).coeff
      ((TensorTheory.Specified.restrictedTheoryFunctor C U).op.obj i.as)).mapComp f.toLoc g.toLoc)
    ((TensorTheory.Specified.tensorRows k).comp_square f g
      (TensorTheory.Specified.Context.between (inside i.as.unop)).arrow.op)
    (TensorTheory.Specified.chosenContext_scalarComposition C inside i.as.unop f g)
  simpa only [NativeTowerComponent, towerV, towerU, cellF, cellG, cellFG,
    TensorTheory.Specified.chosenModels, Functor.toPseudoFunctor'_obj, Functor.comp_obj] using completed

end ActualSpecifiedTower

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport
