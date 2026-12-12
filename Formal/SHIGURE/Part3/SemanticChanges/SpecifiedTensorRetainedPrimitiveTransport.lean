import Formal.SHIGURE.Part3.SemanticChanges.FixedPrimitiveCommaTransport
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedNestedRows
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawStates
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientReduct
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedCoefficientRows

/-! # Fixed translations of the retained specified diagrams

Theorem 7.6 uses the two retained model fibers independently. The coefficient
action factors through the auxiliary completion only after starting with an
original model, so no admissibility of the ambient raw datum is required.

## Implementation notes

Use the full pair of model fibers of Theorem 7.6. Requiring the raw
diagram to admit completion in advance would discard coefficient images
whose support is known only from a model in the original fiber.
-/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained

open CategoryTheory Opposite TensorRealization RawCompletion

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) {U V : A.ContextFamily}
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((A.rep f).comp (RawShared.inclusion (names i))).program (RawShared.inclusion (names l)).program)
  (treesU : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (U.val i)).total (U.val l).total)
  (treesV : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (V.val i)).total (V.val l).total)
  (keptRelations : ∀ {i l : J} (f : i ⟶ l) r,
    (A.rep f).relation ((names i).val.onRel r) = (names l).val.onRel r)
  (keptPartials : ∀ {i l : J} (f : i ⟶ l) p,
    (A.rep f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p)
  (R : CommAlgCat.{u} k) (D : TensorDomainStructure.Diagrams R K)

variable {i l : J} (f : i ⟶ l)

local notation "pull[" C "," tree "," B "," datum "]" =>
  pullback A C names (@kept) tree (@keptRelations) (@keptPartials) B datum f
local notation "read[" C "," tree "," B "," datum "]" =>
  rawStateEquiv A C names (@kept) tree (@keptRelations) (@keptPartials) B datum f

/-- Theorem 7.6. The supported context cell acts on both original model
fibers and all independent primitive comparison squares above the fixed f. -/
def retainedPrimitiveContextEvaluation (a : U ≤ V) :=
  FixedPrimitiveChange.transportEvaluation
    (F := pull[V, (@treesV), R, D]) (G := pull[U, (@treesU), R, D])
    (read[V, (@treesV), R, D]) (read[U, (@treesU), R, D])
    (nestedContextAt (names i) (a i) R D) (nestedContextAt (names l) (a l) R D)
    (nestedContextChi A a names (@kept) (@treesU) (@treesV) (@keptRelations) (@keptPartials) R D f)

variable {S : CommAlgCat.{u} k} (b : R ⟶ S)

/-- Theorem 7.6. Naturality of completion and coefficient extension gives
the actual pullback cell on original independent fixed models and arrows. -/
theorem originalCoefficientAt_square :
    pull[U, (@treesU), R, D] ⋙ originalCoefficientAt A U names R D i b =
      originalCoefficientAt A U names R D l b ⋙ pull[U, (@treesU), S, (coefficientImage R b D)] := by
  let rowsChange :=
    originalToCompletedRows A U names (@kept) (@treesU) (@keptRelations) (@keptPartials) R D ≫
      nativeCoefficientRows A U names (@kept) (@treesU) (@keptRelations) (@keptPartials) R (complete R D) b
  exact congrArg Cat.Hom.toFunctor (rowsChange.naturality f.op)

/-- Theorem 7.6. The coefficient comparison intertwines evaluation at f
and the native action on all comma squares, before varying the translation. -/
def retainedPrimitiveCoefficientEvaluation :=
  FixedPrimitiveChange.transportEvaluation
    (F := pull[U, (@treesU), R, D]) (G := pull[U, (@treesU), S, (coefficientImage R b D)])
    (read[U, (@treesU), R, D]) (read[U, (@treesU), S, (coefficientImage R b D)])
    (originalCoefficientAt A U names R D i b) (originalCoefficientAt A U names R D l b)
    (eqToIso (originalCoefficientAt_square A names (@kept) (@treesU) (@keptRelations) (@keptPartials) R D f b))

end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
