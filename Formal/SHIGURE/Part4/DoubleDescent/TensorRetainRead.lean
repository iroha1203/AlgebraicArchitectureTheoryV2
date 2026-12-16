import Formal.SHIGURE.Part4.DoubleDescent.TensorRetainDomains
import Formal.SHIGURE.Part4.DoubleDescent.TensorBridgeEquivalence

/-! # Reading a retained model in every declaration scope of Definition 10.4 -/

noncomputable section
namespace SHIGURE.TensorBridge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields TensorDecl
open SheafBridge (includeSort retained)
universe u v w t a b c d
variable {S : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}

open scoped ZeroObject
variable (h : V ≤ U) (A : Whole S U)

/-- The two inclusions and two partial values are compared on the same domain. -/
private theorem same_value {I O : S.Modules} {D : QC S} {j k : D.obj ⟶ I}
    {p q : D.obj ⟶ O} {m : Mono j} {n : Mono k} (e : j = k) (v : p = q) :
    (⟨D,j,m,p⟩ : PartialValue I O) = ⟨D,k,n,q⟩ := by
  subst k q
  rfl

/-- Retaining the actual auxiliary modules restricts all declarations, including
the submodules and the values specified on those submodules. -/
theorem decompose_keep :
    decompose ((keep h S).obj A) = (res (rules S P) h).obj (decompose A) := by
  let B := (res (rules S P) h).obj (decompose A)
  have hv : (decompose ((keep h S).obj A)).value = B.value := by
    funext d hd
    cases d with
    | sort _ => rfl
    | law _ => rfl
    | total f => exact congrArg ULift.up (keep_total h A ⟨f,hd⟩)
    | quantity q => exact congrArg ULift.up (keep_quantity h A ⟨q,hd⟩)
    | relation r =>
      apply same_value
      · exact keep_inclusion h A (.inl ⟨r,hd⟩) _ _ (keep_relation_frame h A ⟨r,hd⟩)
      · rfl
    | partialOp p =>
      apply same_value
      · exact keep_inclusion h A (.inr ⟨p,hd⟩) _ _ (keep_partial_frame h A ⟨p,hd⟩)
      · exact keep_value h A ⟨p,hd⟩
  exact congrArg (fun v => (⟨B.carrier,v⟩ : LocalData S V)) hv

end SHIGURE.TensorBridge
