import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalUnits
import Formal.SHIGURE.Part4.DoubleDescent.GridLawsDetection

/-! # Supported sheaf records in Definition 10.7 and Theorem 10.8

## Implementation notes

Keep the diagram in the category of all sheaf structures. Passing to a
single full subcategory of Law models would impose the same conditions
at every vertex. Instead each vertex has its own family of written Laws,
including its own reference sets. The joint support hypothesis lets
`laws_iff` detect these conditions on the original double restriction.
-/

noncomputable section
namespace SHIGURE.SheafGrid
open AlgebraicGeometry CategoryTheory Copying SheafSupport SheafBridge
  EvaluatedDescent PrimitiveLocal
universe u v w t s
variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (K : DeclarationCover U)
  {J : Type v} {I : J → Type w} (L : ∀ j, I j → Written P)
  (joint : ∀ j, SupportCover.Together K (fun i => (L j i).refs))

/-- The sheaf instance of Theorem 10.8 uses the two lifts of Theorem 10.6
and tests each Law on the cells containing its closed support. -/
def primitiveInput : RealizedLocal.Input J (Whole S U) (Double C K) where
  R := (coeffStage C K).restrict
  equiv := restrict_equiv C K
  UC := SheafGrid.UC C K
  CU := SheafGrid.CU C K
  P j X := satisfies (L j) X
  Q j := localLaws C K (L j)
  detect j := laws_iff C K (L j) (joint j)
  stable j {_ _} e h := local_transport C K (L j) e h

/-- The vertex comparison for `primitiveInput` is the marked sheaf
comparison of Theorem 10.6 for the given two covers. -/
theorem primitiveInput_xi : (primitiveInput C K L joint).xi = xi C K := rfl

include joint in
/-- Definition 10.7 for sheaf records with supported Laws, diagram
tests and unit conditions on sections over the same open cover. -/
theorem primitiveUnits [Category.{t} J] (H : Tests J) {Λ : J → Type s}
    (g : ∀ j, Λ j → Γ(S, ⊤)) :
    Local (DiagramDescent.diagrams J (coeffStage C K).restrict)
      (accepts H (fun j (X : Whole S U) => satisfies (L j) X ∧ ∀ a, IsUnit (g j a)))
      (accepts H (fun j X => localLaws C K (L j) X ∧
        ∀ a i, IsUnit ((C.f i).appTop (g j a)))) :=
  ((primitiveInput C K L joint).units C.f (fun x => ⟨C.idx x, C.covers x⟩) g).records H

end SHIGURE.SheafGrid
