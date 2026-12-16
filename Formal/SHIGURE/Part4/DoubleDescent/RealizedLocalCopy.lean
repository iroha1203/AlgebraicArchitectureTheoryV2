import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalSheaf
import Formal.SHIGURE.Part4.DoubleDescent.GridCopyComparison

/-! # Supported finite copying records in Definition 10.7 and Theorem 10.8

## Implementation notes

Use the full subcategories of finite copies so that both reconstructions
retain simultaneous local splitting. A choice of splitting cover would
introduce extra markings on the records. The inclusion of the local full
subcategory sends each comparison to the sheaf comparison needed to
transport the written Laws.
-/

noncomputable section
namespace SHIGURE.SheafGrid
open AlgebraicGeometry CategoryTheory Copying DeclarationContext.Selected
  SheafSupport FiniteCopy EvaluatedDescent PrimitiveLocal
universe u v w t s
variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (K : DeclarationCover U)
  [Finite U.Retained] {J : Type v} {I : J → Type w} (L : ∀ j, I j → Written P)
  (joint : ∀ j, SupportCover.Together K (fun i => (L j i).refs))

/-- For the finite declarations and carriers of Theorem 10.3, test the
supported Laws of Definition 10.7 on the underlying sheaf structures. -/
def copyPrimitiveInput : RealizedLocal.Input J
    (split (S := S) (theory U)).FullSubcategory (localSplit C K).FullSubcategory where
  R := copyRestriction C K
  equiv := copy_equiv C K
  UC := copyUC C K
  CU := copyCU C K
  P j X := satisfies (U := U) (L j) X.obj
  Q j X := localLaws C K (L j) X.obj
  detect j X := laws_iff C K (L j) (joint j) X.obj
  stable j {_ _} e := local_transport C K (L j) ((localSplit C K).ι.mapIso e)

/-- The vertex comparison for `copyPrimitiveInput` retains the finite
copying lifts and their markings from Theorem 10.6. -/
theorem copyPrimitiveInput_xi :
    (copyPrimitiveInput C K L joint).xi = copyXi C K := rfl

/-- Forgetting the finite splitting recovers the sheaf comparison of
Theorem 10.6 with the same supported tests at every vertex. -/
theorem copyPrimitiveInput_forget_xi (X : (localSplit C K).FullSubcategory) :
    (split (S := S) (theory U)).ι.mapIso ((copyPrimitiveInput C K L joint).xi.app X) =
      (primitiveInput C K L joint).xi.app X.obj :=
  forget_copyXi C K X

include joint in
/-- Definition 10.7 for finite copying records with supported Laws,
diagram tests and units on the coefficient charts of Theorem 10.3. -/
theorem copyPrimitiveUnits [Category.{t} J] (H : Tests J) {Λ : J → Type s}
    (g : ∀ j, Λ j → Γ(S, ⊤)) :
    Local (DiagramDescent.diagrams J (copyRestriction C K))
      (accepts H (fun j (X : (split (S := S) (theory U)).FullSubcategory) =>
        satisfies (U := U) (L j) X.obj ∧ ∀ a, IsUnit (g j a)))
      (accepts H (fun j (X : (localSplit C K).FullSubcategory) =>
        localLaws C K (L j) X.obj ∧ ∀ a i, IsUnit ((C.f i).appTop (g j a)))) :=
  ((copyPrimitiveInput C K L joint).units C.f (fun x => ⟨C.idx x, C.covers x⟩) g).records H

end SHIGURE.SheafGrid
