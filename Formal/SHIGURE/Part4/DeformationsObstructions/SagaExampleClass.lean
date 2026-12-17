import Formal.SHIGURE.Part4.DeformationsObstructions.SagaExampleLocal
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaLiftClass
import Formal.SHIGURE.Part4.DeformationsObstructions.CechLiftTest

/-! # Strictly matching states and a nonzero difference of equation lifts -/

noncomputable section
namespace SHIGURE.Saga
open CategoryTheory Opposite
universe u v w t r s
variable {C : Type u} [Category.{v} C]

namespace IntegerTest
open Cech Cech.Test

/-- The global integer is restricted by the identity on each nonempty region. -/
def restriction (A : Diagram) (n : ℤ) : data.semanticLifts.fiber A := n

/-- The strict matching map is the same actual map as in the integer cover test. -/
theorem strict_matching :
    Function.Bijective (data.semanticLifts.matching restriction (fun _ _ => rfl)) :=
  Cech.Test.strict

/-- The actual integer state yields vanishing even for the independently chosen lifts. -/
theorem zero_class : data.equationLifts.specified = 0 :=
  (data.existence restriction (fun _ _ => rfl) strict_matching).2.mpr ⟨0⟩

/-- Although the specified class vanishes, the given equation lifts fail strict matching. -/
theorem not_matching : ¬ data.equationLifts.Matches data.equations := by
  intro h
  let z : Simplex (Fin 2) 1 := (OrderIso.refl (Fin 2)).toOrderEmbedding
  let A := op (overlap repeatedCover z)
  have e := h z
  change observations.cut (homOfLE (face_le repeatedCover z 0)).op (value _ 1) =
    observations.cut (homOfLE (face_le repeatedCover z 1)).op (value _ 0) at e
  change value A 1 = value A 0 at e
  exact one_ne_zero ((value_zero A 1).mp (e.trans (map_zero _)))

end IntegerTest

end SHIGURE.Saga
