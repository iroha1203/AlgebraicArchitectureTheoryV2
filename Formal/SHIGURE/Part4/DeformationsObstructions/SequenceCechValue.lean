import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceExact
import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffComplex

/-! # Descending the initial coordinate in (13.5)

## Implementation notes

Equation (13.5) reads a representative on the overlap. We use
classOf_surjective to work in the existing cohomology group in which
Theorem 12.5 places its class. Taking a second quotient of cocycles
would require a further identification of the canonical class. Here
class_iff makes evaluation independent of the chosen representative
and evaluate_class computes it on the actual difference of solutions.
-/

noncomputable section
namespace SHIGURE.Alternating


open Cech

/-- Two cocycles give the same class precisely for the same quotient value. -/
theorem class_iff (x y : (delta coeff 1).ker) :
    classOf coeff 1 x = classOf coeff 1 y ↔
      project (readEdge x.val) = project (readEdge y.val) := by
  rw [← sub_eq_zero,← map_sub,classOf_zero (n := 0),exact_iff]
  change project (readEdge (x.val - y.val)) = 0 ↔ _
  rw [map_sub,map_sub,sub_eq_zero]

/-- Project the initial coordinate of a representative to the concrete quotient. -/
def evaluate (x : H coeff 1) : Quot :=
  project (readEdge ((classOf_surjective coeff 1 x).choose).val)

/-- Independence of the representative, including the choice in evaluation. -/
theorem evaluate_class (x : (delta coeff 1).ker) :
    evaluate (classOf coeff 1 x) = project (readEdge x.val) :=
  (class_iff _ x).mp (classOf_surjective coeff 1 _).choose_spec

/-- Evaluation on classes is additive. -/
theorem evaluate_add (x y : H coeff 1) :
    evaluate (x+y) = evaluate x + evaluate y := by
  obtain ⟨x,rfl⟩ := classOf_surjective coeff 1 x
  obtain ⟨y,rfl⟩ := classOf_surjective coeff 1 y
  rw [← map_add,evaluate_class,evaluate_class,evaluate_class]
  change project (readEdge (x.val + y.val)) = _
  rw [map_add,map_add]

end SHIGURE.Alternating
