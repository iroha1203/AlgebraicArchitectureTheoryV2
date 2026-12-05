import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedSignature

/-! # Actual interpretation representatives for mixed syntax

The mixed signature depends only on the original quotient arrow. Generating
its translated syntax reads a representative from that quotient. The choice
does not add a representative or a proof tree to the model's data.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Read one actual interpretation from the original quotient theory arrow. -/
def representative (f : P ⟶ Q) : Interpretation P.theory Q.theory :=
  Quotient.out (ClosedFixedTheory.Hom.theoryHom f)

/-- The read interpretation represents exactly the original arrow. -/
theorem representative_eq (f : P ⟶ Q) :
    Theory.ofInterpretation (representative f) = ClosedFixedTheory.Hom.theoryHom f :=
  Quotient.out_eq _

/-- Its whole sort map is the original quotient sort map. -/
theorem representative_onSort (f : P ⟶ Q) :
    (representative f).onSort = Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) :=
  (Theory.sortMap_ofInterpretation (representative f)).symm.trans
    (congrArg Theory.sortMap (representative_eq f))

/-- The original fixed triangle supplies every fixed-sort identification. -/
theorem representative_fixed_sort (f : P ⟶ Q) (k : K.SortType) :
    (representative f).onSort (P.names.val.onSort k) = Q.names.val.onSort k := by
  rw [representative_onSort]
  exact ClosedFixedTheory.Hom.sortMap_fixed f k

/-- Every other representative of this arrow is equivalent by the actual interpretation relation. -/
theorem representative_equivalent (f : P ⟶ Q) (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f) :
    (representative f).Equivalent i :=
  (Theory.ofInterpretation_eq_iff _ _).mp ((representative_eq f).trans same.symm)

end SHIGURE.SemanticChanges.LiteralMixed
