import Formal.SHIGURE.Part4.DoubleDescent.PolyExchangeFields

/-! # The declaration reduct after base change in Definition 10.4

## Implementation notes

Compare the fields on their own scopes, where they have the same
input profiles. This avoids changing the degree certificate or
choosing any frames of the locally free bundles.
-/

noncomputable section
namespace SHIGURE.PolyBridge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
  DeclarationContext.Selected DeclFields PolyDecl
universe u v w t
variable {S T : Scheme.{u}} (f : T ⟶ S)
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  {r : P.signature.SortType → ℕ} {b : SheafPolynomialDegreeBounds P.signature}
open SheafBridge (includeSort inclusion)
open PolySupport
variable (h : V ≤ U) (A : Whole r b S U)

/-- A retained total operation can be read before or after either restriction. -/
theorem pulled_total (p : Total V) :
    (decompose ((reduct h A).pullback f)).value (.total p.val) p.property =
      (decompose (A.pullback f)).value (.total p.val) (h p.property) := by
  refine Subtype.ext ((pull_total f (reduct h A) p).trans (Eq.trans ?_
    (pull_total f A ⟨p.val, h p.property⟩).symm))
  refine congrArg (pullOperation f _ _) (congrArg Subtype.val ?_)
  exact (decompose_realize_total ((res (rules S P r b) h).obj (decompose A)) p)

/-- The same fieldwise equality for the quantities. -/
theorem pulled_quantity (p : Quantity V) :
    (decompose ((reduct h A).pullback f)).value (.quantity p.val) p.property =
      (decompose (A.pullback f)).value (.quantity p.val) (h p.property) := by
  refine Subtype.ext ((pull_quantity f (reduct h A) p).trans (Eq.trans ?_
    (pull_quantity f A ⟨p.val, h p.property⟩).symm))
  refine congrArg (pullOperation f _ _) (congrArg Subtype.val ?_)
  exact (decompose_realize_quantity ((res (rules S P r b) h).obj (decompose A)) p)

/-- On bounded polynomial objects, both orders yield the same model. -/
theorem reduct_pull : (reduct h A).pullback f = reduct h (A.pullback f) := by
  have hv : (decompose ((reduct h A).pullback f)).value =
      ((res (rules T P r b) h).obj (decompose (A.pullback f))).value := by
    funext d hd
    cases d with
    | sort _ => rfl
    | total p => exact pulled_total f h A ⟨p,hd⟩
    | quantity p => exact pulled_quantity f h A ⟨p,hd⟩
    | relation v => exact False.elim (IsEmpty.false v)
    | partialOp v => exact False.elim (IsEmpty.false v)
    | law _ => exact PUnit.ext _ _
  exact (realize_decompose _).symm.trans
    (congrArg (fun v => realize (⟨(decompose ((reduct h A).pullback f)).carrier,v⟩ :
      LocalData r b T V)) hv)

end SHIGURE.PolyBridge
