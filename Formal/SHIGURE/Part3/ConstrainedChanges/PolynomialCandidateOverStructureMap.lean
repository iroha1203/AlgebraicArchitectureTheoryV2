import Mathlib.CategoryTheory.Comma.Over.Basic
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateWithConstantIndex

/-! # Literal coefficients after forgetting the structure map

## Implementation notes

The forgetful functor out of the over category preserves
identities and compositions definitionally. Remove the comparison
for its own functor law before specializing to marked diagrams.
-/

universe u v b h
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory Opposite

variable {B : Type b} [Category.{h} B] {X : B}
    (G : Pseudofunctor (LocallyDiscrete Bᵒᵖ) Cat.{v,u})

/-- Theorem 8.6 restricts to schemes over a fixed base. At an
identity the coefficient comparison is the original unit. -/
theorem overUnit (T : Over X) :
    ((((Over.forget X).op.toPseudoFunctor.comp G).mapId ⟨op T⟩).hom) =
      (G.mapId ⟨op T.left⟩).hom := by
  simp [Pseudofunctor.comp_mapId, Functor.toPseudoFunctor_mapId]

/-- For Theorem 8.6 the comparison of two changes over the fixed
base is the given comparison on their underlying scheme maps. -/
theorem overPair {T U V : Over X} (f : U ⟶ T) (g : V ⟶ U) :
    ((((Over.forget X).op.toPseudoFunctor.comp G).mapComp f.op.toLoc g.op.toLoc).hom) =
      (G.mapComp f.left.op.toLoc g.left.op.toLoc).hom := by
  simp [Pseudofunctor.comp_mapComp, Functor.toPseudoFunctor_mapComp]

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
