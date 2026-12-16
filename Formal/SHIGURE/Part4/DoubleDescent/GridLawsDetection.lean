import Formal.SHIGURE.Part4.DoubleDescent.GridLawsData

/-! # Detecting positive Laws on all cells of the sheaf grid in Theorem 10.6

## Implementation notes

Use the actual declaration reduct, transporting it through the field
presentation once. On the coefficient side use the open-cover theorem
on arbitrary relative tests. In particular a local existential need
not be witnessed by a section over the whole base.
-/

noncomputable section
namespace SHIGURE.SheafGrid
open AlgebraicGeometry CategoryTheory Copying SheafSupport SheafBridge Reconstruction
universe u v w t
variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (K : DeclarationCover U)
  {J : Type v} (L : J → Written P)

/-- Each supported Law passes to all coefficient charts. The open cover
also reflects it, by the sheaf interpretation on inverse images of tests. -/
theorem open_iff (A : Whole S U) :
    satisfies L A ↔ ∀ a, satisfies L (restrictStructure (C.f a) A) :=
  ⟨fun h a j r => restrictStructure_holdsLaw (C.f a) A _ (h j r),
    fun h j r => holdsLaw_of_openCover C A _ (fun a => h a j r)⟩

variable (joint : SupportCover.Together K (fun j => (L j).refs))

include joint in
/-- Joint support detects all the Laws on the actual declaration reducts. -/
theorem pieces_iff (A : Whole S U) :
    satisfies L A ↔ ∀ i, satisfies L (restrictDeclarations (inclusion (K.subset i)) A) := by
  rw [← realize_decompose A]
  refine (all_chart K (decompose A) _ (Iso.refl _) L joint).trans (forall_congr' fun i => ?_)
  rw [restrict_eq]
  exact Iff.rfl

include joint in
/-- The actual double restriction tests the given family of Laws exactly. -/
theorem laws_iff (A : Whole S U) :
    satisfies L A ↔ localLaws C K L ((coeffStage C K).restrict.obj A) :=
  (pieces_iff K L joint A).trans (forall_congr' fun i =>
    open_iff C L (restrictDeclarations (inclusion (K.subset i)) A))

/-- Restriction on the two full categories of models satisfying the Laws. -/
def lawRestriction :
    (show ObjectProperty (Whole S U) from satisfies L).FullSubcategory ⥤
      (localLaws C K L).FullSubcategory :=
  TensorLaws.restrict (coeffStage C K).restrict (satisfies L) (localLaws C K L)
    (laws_iff C K L joint)

end SHIGURE.SheafGrid
