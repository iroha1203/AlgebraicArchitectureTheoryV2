import Formal.SHIGURE.Part3.SemanticChanges.RetainedSquareTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedJointTransport

/-! # Coefficient comparison on the ordinary tensor context

## Implementation notes

Use the whole comparison of Setting 7.1, with the actual scalar
unit and compositor in the family. Read its equality components
only along the chosen context inclusions.
-/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory

open CategoryTheory NativeCopyingTotalCellReadout
open SHIGURE.ConstrainedChanges.NativeDecoratedTransport

open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {k : Type u} [CommRing k] {J : Type j} [Category.{h} J]
    {A : ChosenInterpretations k J} (ident : ChosenIdentifications.{u,j,h,x} A)
    {U V : ChosenContextFamily ident} (inside : U ≤ V)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S)

/-- Read the mixed comparison of Theorem 7.6 on every object
of the total category of ordinary tensor models. -/
theorem retainedTensorChi_transport :
    isoHomTransport ((tensorContextJointComparison ident inside).naturality b).symm := by
  rw [tensorContextJointComparison_naturality]
  exact retainedSquare_transport (chosenContextChange ident inside R)
    (((tensorRows k).reindex (restrictedTheoryFunctor ident U).op).change b)
    (((tensorRows k).reindex (restrictedTheoryFunctor ident V).op).change b)
    (chosenContextChange ident inside S) (tensorContextScalarModification ident inside b)
    (fun i => Cat.ext (Context.coefficientSquare (inside i.as.unop) b)) (fun _ => rfl)

end SHIGURE.SemanticChanges.TensorTheory
