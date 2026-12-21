import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphObjects
import Formal.SHIGURE.Part2.Realizations.TensorExpressions

/-! # Evaluating written tensor equations on local tables (Theorem 22.2a)

## Implementation notes

The structural maps of Chapter 4 only use the modules assembled from the
sort tables. We reuse them directly. Operations and quantities use the
linear extensions of the singleton graphs, and every composite is evaluated
recursively. Testing a written equation only at tuples of generators would
require a separate spanning argument for each nested tensor shape. We test
all vectors of the source module, including sums of pure tensors.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorGraphs.Object

variable {R : Type u} [CommRing R] {σ : Signature.{u}}
    (A : Object R σ) {X Y : TensorShape σ.SortType}

/-- Read the operation leaves from the graphs and evaluate the expression
by the indicated linear operations and structural maps. -/
def evaluate {X Y : TensorShape σ.SortType} : TensorExpression R σ X Y → (X.module A.assemble →ₗ[R] Y.module A.assemble)
  | .id _ => LinearMap.id
  | .zero _ _ => 0
  | .total f => MultilinearGraphs.linear (A.total f)
  | .quantity q => MultilinearGraphs.linear (A.quantity q)
  | .comp f g => (evaluate g).comp (evaluate f)
  | .tensor f g => TensorProduct.map (evaluate f) (evaluate g)
  | .add f g => evaluate f + evaluate g
  | .smul r f => r • evaluate f
  | .swap x y => TensorExpression.eval A.assemble (.swap x y)
  | .assoc x y z => TensorExpression.eval A.assemble (.assoc x y z)
  | .assocInv x y z => TensorExpression.eval A.assemble (.assocInv x y z)
  | .leftUnit x => TensorExpression.eval A.assemble (.leftUnit x)
  | .leftUnitInv x => TensorExpression.eval A.assemble (.leftUnitInv x)
  | .rightUnit x => TensorExpression.eval A.assemble (.rightUnit x)
  | .rightUnitInv x => TensorExpression.eval A.assemble (.rightUnitInv x)
  | .emptyArguments => TensorExpression.eval A.assemble .emptyArguments
  | .emptyArgumentsInv => TensorExpression.eval A.assemble .emptyArgumentsInv
  | .singleArgument s => TensorExpression.eval A.assemble (.singleArgument s)
  | .singleArgumentInv s => TensorExpression.eval A.assemble (.singleArgumentInv s)
  | .permuteArguments e h => TensorExpression.eval A.assemble (.permuteArguments e h)
  | .combineArguments e h => TensorExpression.eval A.assemble (.combineArguments e h)
  | .splitArguments e h => TensorExpression.eval A.assemble (.splitArguments e h)

/-- The local evaluation of an operation on a generating tensor is its observed output. -/
theorem evaluate_total (f : σ.Total) (x) :
    A.evaluate (.total f) (PiTensorProduct.tprod R x) = FunctionGraph.value (A.total f).val x :=
  MultilinearGraphs.linear_tprod (A.total f) x

/-- Quantities also return their observed outputs on pure tensors. -/
theorem evaluate_quantity (q : σ.Quantity) (x) :
    A.evaluate (.quantity q) (PiTensorProduct.tprod R x) =
      FunctionGraph.value (A.quantity q).val x :=
  MultilinearGraphs.linear_tprod (A.quantity q) x

/-- Every expression including sums, composites and tensor products has its native value. -/
theorem evaluate_eq (e : TensorExpression R σ X Y) : A.evaluate e = e.eval A.assemble := by
  induction e with
  | comp f g hf hg => exact congrArg₂ (fun a b => LinearMap.comp b a) hf hg
  | tensor f g hf hg => exact congrArg₂ TensorProduct.map hf hg
  | add f g hf hg => exact congrArg₂ (· + ·) hf hg
  | smul r f hf => exact congrArg (r • ·) hf
  | _ => rfl

/-- The table test for a written Law compares the outputs on every source vector. -/
def Satisfies (law : TensorLaw R σ) : Prop :=
  ∀ x, A.evaluate law.left x = A.evaluate law.right x

/-- Assembly both preserves and reflects each Law. -/
theorem satisfies_iff (law : TensorLaw R σ) : A.Satisfies law ↔ law.holds A.assemble := by
  simp only [Satisfies, TensorLaw.holds, evaluate_eq]
  exact ⟨LinearMap.ext, fun h x => DFunLike.congr_fun h x⟩

/-- The identity map of the tensor unit satisfies its own equation. -/
theorem unit_identity : A.Satisfies ⟨.unit, .unit, .id _, .id _⟩ := fun _ => rfl

/-- For nonzero coefficients the identity on the tensor unit differs from zero. -/
theorem unit_nonzero [Nontrivial R] :
    ¬ A.Satisfies ⟨.unit, .unit, .id _, .zero _ _⟩ := by
  intro h
  exact (one_ne_zero : (1 : R) ≠ 0) (h (1 : R))

end SHIGURE.Reconstruction.TensorGraphs.Object
