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

/-- A strict list of composable original changes. Adjacent edges share
their original fixed vertex models, while each H is chosen independently. -/
structure FixedRawChain (n : ℕ) where
  index : Fin (n + 1) → J
  model (i : Fin (n + 1)) : FixedCopyingModel (names (index i)) data
  theoryArrow (i : Fin n) : index i.castSucc ⟶ index i.succ
  shared (i : Fin n) : SharedTheoryArrow D names (theoryArrow i)
  maps (i : Fin n) :
    FixedPrimitiveModelMap (U.property.representative (theoryArrow i)).restrictedInterpretation
      (names (index i.castSucc)) data (model i.castSucc) (model i.succ).model
      (fixedQuotientEndpoint (shared i) (model i.succ)).fixed

variable {D names data} {n : ℕ}

namespace FixedRawChain

/-- Each vertex retains the actual original allowed index and independent fixed model. -/
def vertex (X : FixedRawChain D names data n) (i : Fin (n + 1)) : FixedTotal D names data :=
  ⟨⟨X.index i, (X.model i).model⟩, (X.model i).fixed⟩

/-- The complete raw adjacent change uses its original allowed theory arrow and H. -/
def rawEdge (X : FixedRawChain D names data n) (i : Fin n) : FixedRawChange D names data :=
  ⟨X.index i.castSucc, X.index i.succ, X.theoryArrow i, X.shared i,
    X.model i.castSucc, X.model i.succ, X.maps i⟩

def nativeEdge (X : FixedRawChain D names data n) (i : Fin n) :
    X.vertex i.castSucc ⟶ X.vertex i.succ :=
  FixedTotal.homMk (X.rawEdge i).totalHom (X.rawEdge i).totalHom_fixed

/-- Every finite list of original admissible H gives an actual nerve simplex. -/
def toNerve (X : FixedRawChain D names data n) : FixedNerve D names data n :=
  ⟨ComposableArrows.mkOfObjOfMapSucc X.vertex X.nativeEdge⟩

/-- The nerve reads the whole original native H on an adjacent edge. -/
theorem toNerve_adjacent (X : FixedRawChain D names data n) (i : Fin n) :
    changeNerveEdge X.toNerve i.castSucc i.succ (by exact Nat.le_succ i.val) = X.nativeEdge i := by
  change (ComposableArrows.mkOfObjOfMapSucc X.vertex X.nativeEdge).map' i.val (i.val + 1) = _
  exact ComposableArrows.mkOfObjOfMapSucc_map_succ X.vertex X.nativeEdge i.val i.isLt

end FixedRawChain

/-- Every actual nerve edge recovers its entire original fixed primitive data. -/
def fixedNerveRawEdge (X : FixedNerve D names data n)
    (i l : Fin (n + 1)) (hil : i ≤ l) : FixedRawChange D names data :=
  (fixedRawArrowCategoryEquiv D names data).symm (Arrow.mk (changeNerveEdge X i l hil))

theorem fixedNerveRawEdge_arrow (X : FixedNerve D names data n)
    (i l : Fin (n + 1)) (hil : i ≤ l) :
    fixedArrow D names data (fixedNerveRawEdge X i l hil) = Arrow.mk (changeNerveEdge X i l hil) :=
  (fixedRawArrowCategoryEquiv D names data).apply_symm_apply _

/-- Reading an adjacent edge gives the exact original raw object, with no
choice or loss of its carrier maps or endpoint data. -/
theorem FixedRawChain.toNerve_adjacent_readback (X : FixedRawChain D names data n) (i : Fin n) :
    fixedNerveRawEdge X.toNerve i.castSucc i.succ (by exact Nat.le_succ i.val) = X.rawEdge i := by
  unfold fixedNerveRawEdge
  rw [X.toNerve_adjacent]
  exact (fixedRawArrowCategoryEquiv D names data).symm_apply_apply (X.rawEdge i)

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
