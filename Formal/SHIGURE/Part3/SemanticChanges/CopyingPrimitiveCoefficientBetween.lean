import Formal.SHIGURE.Part3.SemanticChanges.CopyingSharedEndpoint
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedCoefficientAction
import Formal.SHIGURE.Part3.SemanticChanges.FixedPrimitiveStrictPasting

/-! # Copying restrictions at fixed endpoints before and after base change

## Implementation notes

Theorem 7.6 uses separately prescribed shared structures on the schemes.
Keeping their actual equalities makes the intermediate category in an
iterated restriction agree with the source category of the next action.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.CopyingTheory.FixedCopyingModel
open CategoryTheory AlgebraicGeometry Opposite Copying NativeCopyingTotalConsumers

variable {X Y Z : Scheme.{u}ᵒᵖ} {K : Signature.{u}} {T : Theory.{u}} (n : Subsignature K T.signature)
  {A : SheafStructure K (Scheme.zariskiTopology.over X.unop)}
  {B : SheafStructure K (Scheme.zariskiTopology.over Y.unop)}
  {C : SheafStructure K (Scheme.zariskiTopology.over Z.unop)}

/-- Theorem 7.6. Restrict along a scheme morphism with prescribed target data. -/
def coefficientBetween (b : X ⟶ Y) (p : restrictStructure b.unop A = B) :
    FixedCopyingModel (S := T) n A ⥤ FixedCopyingModel (S := T) n B := by
  subst B
  exact coefficient b.unop

/-- Forgetting shared identities recovers the literal restriction of all sheaf maps. -/
theorem coefficientBetween_forget (b : X ⟶ Y) (p : restrictStructure b.unop A = B) :
    coefficientBetween n b p ⋙ forget = forget ⋙ restrictCopyingCoefficients T b.unop := by
  subst B
  rfl

/-- Equality of the native functors retains both the fixed objects and the fixed arrows. -/
theorem functor_eq_of_forget {D : Type*} [Category* D]
    {L M : D ⥤ FixedCopyingModel (S := T) n A} (h : L ⋙ forget = M ⋙ forget) : L = M := by
  exact FixedPrimitiveChange.reflectFixedActions (forget (S := T) (names := n) (data := A))
    (fun _ _ e => eq_of_model_eq e) h

/-- Theorem 7.6. The sheaf coefficient unit preserves the exact shared endpoint. -/
theorem coefficientBetween_id :
    coefficientBetween n (𝟙 X) (fixedCoefficientData_id A) = 𝟭 _ := by
  apply functor_eq_of_forget
  rw [coefficientBetween_forget, show (𝟙 X : X ⟶ X).unop = 𝟙 X.unop from rfl,
    restrictCopyingCoefficients_id, Functor.comp_id, Functor.id_comp]

/-- Theorem 7.6. The same fixed endpoint is reached by both coefficient routes. -/
theorem coefficientBetween_comp (b : X ⟶ Y) (c : Y ⟶ Z)
    (p : restrictStructure b.unop A = B) (q : restrictStructure c.unop B = C) :
    coefficientBetween n b p ⋙ coefficientBetween n c q =
      coefficientBetween n (b ≫ c) (fixedCoefficientData_comp b c p q) := by
  apply functor_eq_of_forget
  rw [Functor.assoc, coefficientBetween_forget, ← Functor.assoc, coefficientBetween_forget,
    Functor.assoc, restrictCopyingCoefficients_comp, coefficientBetween_forget]
  rfl

end SHIGURE.SemanticChanges.CopyingTheory.FixedCopyingModel

namespace SHIGURE.SemanticChanges.CopyingTheory.SharedPrimitiveChange
open AlgebraicGeometry CategoryTheory Opposite Copying FixedCopyingModel FixedPrimitiveChange
  NativeCopyingTotalConsumers

variable {X Y Z : Scheme.{u}ᵒᵖ} {K : Signature.{u}} {S T : Theory.{u}}
  {i : Interpretation S T} {left : Subsignature K S.signature} {right : Subsignature K T.signature}
  (kept : PreservesSharedTheoryTriangle (Theory.ofInterpretation i) left right)
  {A : SheafStructure K (Scheme.zariskiTopology.over X.unop)}
  {B : SheafStructure K (Scheme.zariskiTopology.over Y.unop)}
  {C : SheafStructure K (Scheme.zariskiTopology.over Z.unop)}

/-- Theorem 7.6. The original quotient-compatible copying square
between the prescribed shared restrictions. -/
theorem coefficientBetween_square (b : X ⟶ Y) (p : restrictStructure b.unop A = B) :
    quotientPullback kept A ⋙ coefficientBetween left b p =
      coefficientBetween right b p ⋙ quotientPullback kept B := by
  subst B
  exact coefficient_square_fixed kept A b.unop

/-- Theorem 7.6. The fixed sheaf coefficient unit on arbitrary primitive states. -/
def primitiveCoefficientUnit (A : SheafStructure K (Scheme.zariskiTopology.over X.unop)) :=
  presentUnitOfEq (comparisonEquivalence kept A)
    (coefficientBetween_square kept (𝟙 X) (fixedCoefficientData_id A))
    (coefficientBetween_id left) (coefficientBetween_id right)

/-- Theorem 7.6. The two coefficient actions on all primitive squares
use the identical given data at the common intermediate scheme. -/
def primitiveCoefficientComposition (b : X ⟶ Y) (c : Y ⟶ Z)
    (p : restrictStructure b.unop A = B) (q : restrictStructure c.unop B = C) :=
  presentTowerOfEq (comparisonEquivalence kept A) (comparisonEquivalence kept B)
    (comparisonEquivalence kept C)
    (coefficientBetween_square kept b p) (coefficientBetween_square kept c q)
    (coefficientBetween_square kept (b ≫ c) (fixedCoefficientData_comp b c p q))
    (coefficientBetween_comp left b c p q) (coefficientBetween_comp right b c p q)

end SHIGURE.SemanticChanges.CopyingTheory.SharedPrimitiveChange
