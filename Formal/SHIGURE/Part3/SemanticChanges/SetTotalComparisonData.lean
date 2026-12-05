import Formal.SHIGURE.Part3.SemanticChanges.TotalComparisonSquares
import Formal.SHIGURE.Part3.SemanticChanges.SetTotalIsoReadout
import Formal.SHIGURE.Part1.TheorySortMaps

/-! # All four original comparison isomorphisms in the set realization

Theorem 7.6 takes two independent theory isomorphisms and two independent
isomorphisms of the actual models. The dependent sum below retains these
whole isomorphisms. Its state equation uses both actual pullback
compositors and the transport induced by the theory equation.

## Implementation notes

The input is a literal dependent sum of the original Part I data, rather
than selected total isomorphisms. The model semantics has strict functor
comparisons; `TotalModel.state_comp` identifies their `eqToHom` transports
with the actual pseudofunctor compositors used by `TotalComparisonData`.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory

/-- Theorem 7.6's four independent isomorphisms, for arbitrary actual total models. -/
abbrev SetTotalComparisonData (X₀ X₁ Y₀ Y₁ : TotalModel.{u}) :=
  Σ α : X₀.base ≅ Y₀.base, Σ β : X₁.base ≅ Y₁.base,
    (X₀.fiber ≅ (Theory.modelPullback α.hom).obj Y₀.fiber) ×
    (X₁.fiber ≅ (Theory.modelPullback β.hom).obj Y₁.fiber)

namespace SetTotalComparisonData

variable {X₀ X₁ Y₀ Y₁ : TotalModel.{u}}

/-- Assemble the generic comparison data from all four original isomorphisms. -/
def toRaw (d : SetTotalComparisonData X₀ X₁ Y₀ Y₁) :
    TotalComparisonData setTheorySemantics X₀ X₁ Y₀ Y₁ :=
  ⟨⟨d.1, d.2.2.1⟩, ⟨d.2.1, d.2.2.2⟩⟩

/-- Read all four whole isomorphisms from generic comparison data. -/
def ofRaw (d : TotalComparisonData setTheorySemantics X₀ X₁ Y₀ Y₁) :
    SetTotalComparisonData X₀ X₁ Y₀ Y₁ :=
  ⟨d.source.theoryIso, d.target.theoryIso, d.source.stateIso, d.target.stateIso⟩

/-- Reverse readout restores the entire original dependent sum. -/
@[simp] theorem ofRaw_toRaw (d : SetTotalComparisonData X₀ X₁ Y₀ Y₁) :
    ofRaw d.toRaw = d := by
  rcases d with ⟨α, β, a, b⟩
  rfl

/-- Assembly restores both complete generic endpoint comparisons. -/
@[simp] theorem toRaw_ofRaw
    (d : TotalComparisonData setTheorySemantics X₀ X₁ Y₀ Y₁) :
    (ofRaw d).toRaw = d := by
  rcases d with ⟨⟨α, a⟩, ⟨β, b⟩⟩
  rfl

/-- The literal four-isomorphism data and generic raw comparison data are equivalent. -/
def equiv (X₀ X₁ Y₀ Y₁ : TotalModel.{u}) :
    SetTotalComparisonData X₀ X₁ Y₀ Y₁ ≃
      TotalComparisonData setTheorySemantics X₀ X₁ Y₀ Y₁ where
  toFun := toRaw
  invFun := ofRaw
  left_inv := ofRaw_toRaw
  right_inv := toRaw_ofRaw

/-- Reverse readout recovers the whole original source theory isomorphism. -/
@[simp] theorem toRaw_source_theory (d : SetTotalComparisonData X₀ X₁ Y₀ Y₁) :
    d.toRaw.source.theoryIso = d.1 := rfl

/-- Reverse readout recovers the whole original target theory isomorphism. -/
@[simp] theorem toRaw_target_theory (d : SetTotalComparisonData X₀ X₁ Y₀ Y₁) :
    d.toRaw.target.theoryIso = d.2.1 := rfl

/-- Reverse readout recovers the whole original source state isomorphism. -/
@[simp] theorem toRaw_source_state (d : SetTotalComparisonData X₀ X₁ Y₀ Y₁) :
    d.toRaw.source.stateIso = d.2.2.1 := rfl

/-- Reverse readout recovers the whole original target state isomorphism. -/
@[simp] theorem toRaw_target_state (d : SetTotalComparisonData X₀ X₁ Y₀ Y₁) :
    d.toRaw.target.stateIso = d.2.2.2 := rfl

/-- Theorem 7.6's first equation is literally `βu = u'α`. -/
def TheorySquare (d : SetTotalComparisonData X₀ X₁ Y₀ Y₁)
    (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁) : Prop :=
  h.base ≫ d.2.1.hom = d.1.hom ≫ h'.base

/-- The source change followed by the target state comparison, including its actual κ. -/
def leftState (d : SetTotalComparisonData X₀ X₁ Y₀ Y₁) (h : X₀ ⟶ X₁) :
    X₀.fiber ⟶ (Theory.modelPullback (h.base ≫ d.2.1.hom)).obj Y₁.fiber :=
  TotalModel.state h ≫ (Theory.modelPullback h.base).map d.2.2.2.hom ≫
    eqToHom (congrArg (fun F : Model Y₁.base ⥤ Model X₀.base => F.obj Y₁.fiber)
      (Theory.modelPullback_comp h.base d.2.1.hom)).symm

/-- The source state comparison followed by the target change, including the other actual κ. -/
def rightState (d : SetTotalComparisonData X₀ X₁ Y₀ Y₁) (h' : Y₀ ⟶ Y₁) :
    X₀.fiber ⟶ (Theory.modelPullback (d.1.hom ≫ h'.base)).obj Y₁.fiber :=
  d.2.2.1.hom ≫ (Theory.modelPullback d.1.hom).map (TotalModel.state h') ≫
    eqToHom (congrArg (fun F : Model Y₁.base ⥤ Model X₀.base => F.obj Y₁.fiber)
      (Theory.modelPullback_comp d.1.hom h'.base)).symm

/-- The state equation uses both κ transports and the explicit theory-square transport. -/
def StateSquare (d : SetTotalComparisonData X₀ X₁ Y₀ Y₁)
    (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁) (q : d.TheorySquare h h') : Prop :=
  d.rightState h' ≫ eqToHom (congrArg
    (fun k : X₀.base ⟶ Y₁.base => (Theory.modelPullback k).obj Y₁.fiber) q.symm) =
    d.leftState h

/-- The literal first equation agrees with the generic theory square. -/
theorem theorySquare_iff (d : SetTotalComparisonData X₀ X₁ Y₀ Y₁)
    (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁) :
    d.TheorySquare h h' ↔ d.toRaw.TheorySquare h h' := Iff.rfl

/-- The strict Set κ expression is the actual left pseudofunctor state composite. -/
theorem leftState_eq (d : SetTotalComparisonData X₀ X₁ Y₀ Y₁) (h : X₀ ⟶ X₁) :
    d.leftState h = d.toRaw.leftState h := by
  rw [TotalComparisonData.leftState_eq]
  change d.leftState h = TotalModel.state (h ≫ d.toRaw.target.toHom)
  rw [TotalModel.state_comp]
  rfl

/-- The other strict Set κ expression is the actual right pseudofunctor state composite. -/
theorem rightState_eq (d : SetTotalComparisonData X₀ X₁ Y₀ Y₁) (h' : Y₀ ⟶ Y₁) :
    d.rightState h' = d.toRaw.rightState h' := by
  rw [TotalComparisonData.rightState_eq]
  change d.rightState h' = TotalModel.state (d.toRaw.source.toHom ≫ h')
  rw [TotalModel.state_comp]
  rfl

/-- The original Set equation is exactly the generic raw state equation, including transport. -/
theorem stateSquare_iff (d : SetTotalComparisonData X₀ X₁ Y₀ Y₁)
    (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁) (q : d.TheorySquare h h') :
    d.StateSquare h h' q ↔ d.toRaw.StateSquare h h' q := by
  change (d.rightState h' ≫ eqToHom _ = d.leftState h) ↔ _
  rw [d.rightState_eq, d.leftState_eq]
  rfl

/-- Theorem 7.6 for all original independent Set comparisons: the two equations
are precisely equality of the actual total composites. -/
theorem square_iff (d : SetTotalComparisonData X₀ X₁ Y₀ Y₁)
    (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁) :
    (∃ q : d.TheorySquare h h', d.StateSquare h h' q) ↔
      d.toRaw.source.toHom ≫ h' = h ≫ d.toRaw.target.toHom := by
  rw [← d.toRaw.square_iff]
  exact exists_congr fun q => d.stateSquare_iff h h' q

end SetTotalComparisonData
end SHIGURE.SemanticChanges
