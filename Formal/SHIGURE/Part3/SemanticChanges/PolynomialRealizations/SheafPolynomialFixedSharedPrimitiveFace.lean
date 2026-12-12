import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitiveComposite
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitivePaths
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveSimplicial

/-! # Computing the edge of an internal face on primitive records

## Implementation notes

Read an edge after evaluating both endpoint identifications. In a raw
path the two incident endpoints need only be isomorphic to the middle
vertex. Composing their records without these identifications would
require a strictly shared intermediate model.
-/

noncomputable section

universe u j h
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges
open LocallyFreePolynomialModels SheafContextFamilies NativeFixedReduct NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} {data : SharedModels X K}
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable (U : NamedContext D K)

/-- Theorem 7.7. Reading after composition agrees with composing the
two full primitive records over the same intermediate model. -/
theorem recover_comp {A B C : FixedTotal D U data} (H : A ⟶ B) (L : B ⟶ C) :
    recover D U (H ≫ L) = primitiveComposite D U (recover D U H) (recover D U L) := by
  apply (primitiveFixedHomEquiv D U A C).injective
  change assemble D U (recover D U (H ≫ L)) = assemble D U _
  rw [assemble_primitiveComposite]
  have read {P Q : FixedTotal D U data} (f : P ⟶ Q) : assemble D U (recover D U f) = f :=
    (primitiveFixedHomEquiv D U P Q).apply_symm_apply f
  rw [read, read, read]

/-- Theorem 7.7. For every path, an edge crossing a deleted vertex
reads as the composite of the two original primitive changes. -/
theorem primitiveFace_comp {n : ℕ}
    (path : RawArrowPaths.Paths (primitiveArrowEquiv D U data) (n + 1))
    (i : Fin (n + 2)) (j k : Fin (n + 1)) (h : j ≤ k)
    (hji : i.succAbove j ≤ i) (hik : i ≤ i.succAbove k) :
    let N := (primitivePathEquivalence D U data (n + 1)).functor.obj path
    recover D U (changeNerveEdge ((changeNerveFace _ i).obj N) j k h) =
      primitiveComposite D U (recover D U (changeNerveEdge N (i.succAbove j) i hji))
        (recover D U (changeNerveEdge N i (i.succAbove k) hik)) := by
  intro N
  exact (congrArg (recover D U) (changeNerveFace_edge_comp _ i N j k h hji hik)).trans
    (recover_comp D U _ _)

end SHIGURE.PolynomialRealizations.FixedShared
