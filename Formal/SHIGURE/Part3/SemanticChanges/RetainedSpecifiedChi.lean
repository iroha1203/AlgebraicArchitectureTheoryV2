import Formal.SHIGURE.Part3.SemanticChanges.RetainedSquareTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedJointTransport

/-! # Coefficient comparison on the specified tensor context

## Implementation notes

Use the whole comparison of Setting 7.1, with the actual scalar
unit and compositor in the family. Read its equality components
only along the chosen context inclusions.
-/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified

open CategoryTheory NativeCopyingTotalCellReadout
open SHIGURE.ConstrainedChanges.NativeDecoratedTransport

open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {k : Type u} [CommRing k] {J : Type j} [Category.{h} J]
    (ident : ChosenContextInterpretations.{u,j,h,x} k J)
    {U V : ident.ContextFamily} (inside : U ≤ V)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S)

/-- The specified partial map and its domain use the same
original context square at each theory index in Setting 7.1. -/
private theorem specifiedRowComparison (i : LocallyDiscrete Jᵒᵖ) :
    (specifiedContextScalarModification ident inside b).hom.as.app i =
      eqToHom (Cat.ext (Context.coefficientSquare (inside i.as.unop) b)) := rfl

/-- Read the mixed comparison of Theorem 7.6 on every object
of the total category of specified tensor models. -/
private theorem retainedSpecifiedScalar_transport :
    isoHomTransport (specifiedContextScalarChi ident inside b) := by
  exact retainedSquare_transport (chosenContextChange ident inside R)
    (((tensorRows k).reindex (restrictedTheoryFunctor ident U).op).change b)
    (((tensorRows k).reindex (restrictedTheoryFunctor ident V).op).change b)
    (chosenContextChange ident inside S) (specifiedContextScalarModification ident inside b)
    (fun i => Cat.ext (Context.coefficientSquare (inside i.as.unop) b))
    (specifiedRowComparison ident inside b)

/-- Recover the same comparison in the family with its
coherent unit and composition from Theorem 7.6. -/
theorem retainedSpecifiedChi_transport :
    isoHomTransport ((specifiedContextJointComparison ident inside).naturality b).symm := by
  rw [specifiedContextJointComparison_naturality]
  exact retainedSpecifiedScalar_transport ident inside b

end SHIGURE.SemanticChanges.TensorTheory.Specified
