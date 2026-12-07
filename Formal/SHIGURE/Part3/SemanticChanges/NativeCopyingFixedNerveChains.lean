import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedChangeGroupoid
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveBase

/-! # Original fixed Copying maps in every degree of the actual change nerve -/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory CopyingTheory

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)
  {K : Signature.{u}} {U : D.ClosedContextFamily} {R : Scheme.{u}ᵒᵖ}
  (names : SharedNames D U K)
  (data : SheafStructure K (Scheme.zariskiTopology.over R.unop))

/-- The actual nerve consists of chains in the original fixed native total category. -/
abbrev FixedNerve (n : ℕ) := ChangeNerveGroupoid (FixedTotal D names data) n

variable {D names data} {n : ℕ}

/-- Every actual nerve edge recovers its entire original fixed primitive data. -/
def fixedNerveRawEdge (X : FixedNerve D names data n)
    (i l : Fin (n + 1)) (hil : i ≤ l) : FixedRawChange D names data :=
  (fixedRawArrowCategoryEquiv D names data).symm (Arrow.mk (changeNerveEdge X i l hil))

/-- Evaluating the recovered original raw edge gives the whole nerve edge. -/
theorem fixedNerveRawEdge_arrow (X : FixedNerve D names data n)
    (i l : Fin (n + 1)) (hil : i ≤ l) :
    fixedArrow D names data (fixedNerveRawEdge X i l hil) = Arrow.mk (changeNerveEdge X i l hil) :=
  (fixedRawArrowCategoryEquiv D names data).apply_symm_apply _

/-- The actual long-edge square at the original two vertices. -/
def fixedNerveNativeLongIso {X Y : FixedNerve D names data n}
    (a : X ⟶ Y) (i l : Fin (n + 1)) (hil : i ≤ l) :
    Arrow.mk (changeNerveEdge X i l hil) ≅ Arrow.mk (changeNerveEdge Y i l hil) :=
  Arrow.isoMk' (changeNerveEdge X i l hil) (changeNerveEdge Y i l hil)
    (a.iso.app i) (a.iso.app l) (changeNerveEdge_comparison a i l hil).symm

/-- A comparison of actual simplices determines the original independent
fixed comparison on every long edge. -/
def fixedNerveLongComparison {X Y : FixedNerve D names data n}
    (a : X ⟶ Y) (i l : Fin (n + 1)) (hil : i ≤ l) :
    FixedRawVertical D names data (fixedNerveRawEdge X i l hil) (fixedNerveRawEdge Y i l hil) :=
  (fixedRawVerticalIsoEquiv D names data _ _).symm
    (eqToIso (fixedNerveRawEdge_arrow X i l hil) ≪≫
      fixedNerveNativeLongIso a i l hil ≪≫
      (eqToIso (fixedNerveRawEdge_arrow Y i l hil)).symm)

/-- Evaluating the recovered raw long-edge comparison gives the original
complete nerve square, with only the canonical object identifications. -/
theorem fixedNerveLongComparison_roundtrip {X Y : FixedNerve D names data n}
    (a : X ⟶ Y) (i l : Fin (n + 1)) (hil : i ≤ l) :
    fixedRawVerticalIsoEquiv D names data _ _ (fixedNerveLongComparison a i l hil) =
      eqToIso (fixedNerveRawEdge_arrow X i l hil) ≪≫
        fixedNerveNativeLongIso a i l hil ≪≫
        (eqToIso (fixedNerveRawEdge_arrow Y i l hil)).symm :=
  (fixedRawVerticalIsoEquiv D names data _ _).apply_symm_apply _

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
