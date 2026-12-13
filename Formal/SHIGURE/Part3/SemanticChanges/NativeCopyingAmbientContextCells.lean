import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingTotalTransport
import Formal.SHIGURE.Part3.SemanticChanges.NativeSetContextRowTransportCoherence

/-! # The actual native Copying context unit and compositor -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)

/-- The strict row map used by the native context change, before taking its total category. -/
private def contextRestrictionRow {U V : D.ClosedContextFamily} (inside : U ≤ V)
    (R : Scheme.{u}ᵒᵖ) : D.copyingModels V R ⟶ D.copyingModels U R where
  app i := (D.copyingContextModelsAt i.unop R).map (homOfLE inside).op
  naturality {_X _Y} f := (D.copyingContextRowsAt R).square (homOfLE inside).op f

/-- Both descriptions give the same original Cat map, including every model map. -/
private theorem contextRestrictionRow_eq {U V : D.ClosedContextFamily} (inside : U ≤ V)
    (R : Scheme.{u}ᵒᵖ) : contextRestrictionRow D inside R = D.copyingContextRestriction inside R := by
  apply NatTrans.ext
  funext i
  exact D.copyingContextModelsAt_map_cat i.unop R (homOfLE inside).op

/-- The actual native total context action is the strict lift of the original Cat map. -/
theorem contextTotal_strict {U V : D.ClosedContextFamily} (inside : U ≤ V)
    (R : Scheme.{u}ᵒᵖ) :
    D.copyingContextModelRestriction inside R =
      StrictSetRowTransport.total (D.copyingContextRestriction inside R) := by
  change StrictSetRowTransport.total (contextRestrictionRow D inside R) =
    StrictSetRowTransport.total (D.copyingContextRestriction inside R)
  exact congrArg StrictSetRowTransport.total (contextRestrictionRow_eq D inside R)

/-- The context unit uses the original whole Cat identity comparison. -/
theorem contextUnit_eq (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ) :
    D.copyingContextModelRestriction (le_refl U) R =
      𝟭 (TotalCategory (D.copyingModels U R).toPseudoFunctor') := by
  rw [contextTotal_strict D, D.copyingContextRestriction_id, StrictSetRowTransport.total_id]

/-- The context compositor uses the original whole Cat composition comparison. -/
theorem contextComposition_eq {U V W : D.ClosedContextFamily}
    (inside : V ≤ W) (smaller : U ≤ V) (R : Scheme.{u}ᵒᵖ) :
    D.copyingContextModelRestriction inside R ⋙ D.copyingContextModelRestriction smaller R =
      D.copyingContextModelRestriction (smaller.trans inside) R := by
  rw [contextTotal_strict D inside R, contextTotal_strict D smaller R,
    contextTotal_strict D (smaller.trans inside) R, ← StrictSetRowTransport.total_comp,
    D.copyingContextRestriction_comp]

/-- Construction 7.4 copying unit. Equality of total restriction along reflexive inclusion with the
identity supplies the comparison by transport. -/
def contextUnit (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ) :
    D.copyingContextModelRestriction (le_refl U) R ≅
      𝟭 (TotalCategory (D.copyingModels U R).toPseudoFunctor') :=
  eqToIso (contextUnit_eq D U R)

/-- The compositor on the two actual total context restrictions. -/
def contextComposition {U V W : D.ClosedContextFamily}
    (inside : V ≤ W) (smaller : U ≤ V) (R : Scheme.{u}ᵒᵖ) :
    D.copyingContextModelRestriction inside R ⋙ D.copyingContextModelRestriction smaller R ≅
      D.copyingContextModelRestriction (smaller.trans inside) R :=
  eqToIso (contextComposition_eq D inside smaller R)

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
