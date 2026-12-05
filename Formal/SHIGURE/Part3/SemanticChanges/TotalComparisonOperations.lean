import Formal.SHIGURE.Part3.SemanticChanges.TotalComparisonArrowIsomorphisms

/-! # Identity, composition and reversal of the independent comparison data

Theorem 7.6 compares arbitrary changing-theory arrows. The full Arrow
classification generates the primitive component equations for each operation.
Their state readouts retain the actual pseudofunctor's η and κ comparisons.

## Implementation notes

Whole Arrow composition generates the two independent equations using their
proved necessary-and-sufficient characterization. This reuses the actual
category laws rather than introducing new coherence inputs for raw data.
-/

universe u v w z

noncomputable section

namespace SHIGURE.SemanticChanges.TotalComparison

open CategoryTheory

variable {J : Type u} [Category.{v} J] {F : TheorySemantics.{u,v,w,z} J}
  {X₀ X₁ Y₀ Y₁ Z₀ Z₁ : TotalCategory F}
  {h : X₀ ⟶ X₁} {h' : Y₀ ⟶ Y₁} {h'' : Z₀ ⟶ Z₁}

/-- Identity comparison, with its actual η state rather than a strict fiber identity. -/
def refl (F : TheorySemantics.{u,v,w,z} J) {X₀ X₁ : TotalCategory F} (h : X₀ ⟶ X₁) :
    TotalComparison F h h := ofArrowIso (Iso.refl (Arrow.mk h))

/-- Compose independent comparisons through the whole actual Arrow square. -/
def trans (c : TotalComparison F h h') (d : TotalComparison F h' h'') :
    TotalComparison F h h'' := ofArrowIso (c.toArrowIso ≪≫ d.toArrowIso)

/-- Reverse an arbitrary comparison, retaining both original inverse endpoint arrows. -/
def symm (c : TotalComparison F h h') : TotalComparison F h' h :=
  ofArrowIso c.toArrowIso.symm

/-- Identity data evaluates to the actual identity comparison. -/
@[simp] theorem toArrowIso_refl (h : X₀ ⟶ X₁) :
    (refl F h).toArrowIso = Iso.refl (Arrow.mk h) := toArrowIso_ofArrowIso _

/-- Raw composition evaluates to composition of the whole original Arrow comparisons. -/
@[simp] theorem toArrowIso_trans (c : TotalComparison F h h') (d : TotalComparison F h' h'') :
    (c.trans d).toArrowIso = c.toArrowIso ≪≫ d.toArrowIso := toArrowIso_ofArrowIso _

/-- Raw reversal evaluates to the inverse of the whole original Arrow comparison. -/
@[simp] theorem toArrowIso_symm (c : TotalComparison F h h') :
    c.symm.toArrowIso = c.toArrowIso.symm := toArrowIso_ofArrowIso _

/-- The source theory of the identity comparison is the original identity. -/
@[simp] theorem refl_sourceTheory (h : X₀ ⟶ X₁) :
    (refl F h).val.source.theoryIso.hom = 𝟙 X₀.base := rfl

/-- The target theory of the identity comparison is independently the target identity. -/
@[simp] theorem refl_targetTheory (h : X₀ ⟶ X₁) :
    (refl F h).val.target.theoryIso.hom = 𝟙 X₁.base := rfl

/-- The source identity state is η inverse from the actual pseudofunctor. -/
theorem refl_sourceState (h : X₀ ⟶ X₁) :
    (refl F h).val.source.stateIso.hom =
      (F.mapId ⟨Opposite.op X₀.base⟩).inv.toNatTrans.app X₀.fiber := by
  change (ofArrowIso (Iso.refl (Arrow.mk h))).val.source.stateIso.hom = _
  rw [ofArrowIso_sourceStateHom]
  rfl

/-- The target identity state also uses its own actual η inverse. -/
theorem refl_targetState (h : X₀ ⟶ X₁) :
    (refl F h).val.target.stateIso.hom =
      (F.mapId ⟨Opposite.op X₁.base⟩).inv.toNatTrans.app X₁.fiber := by
  change (ofArrowIso (Iso.refl (Arrow.mk h))).val.target.stateIso.hom = _
  rw [ofArrowIso_targetStateHom]
  rfl

/-- Composition retains the original composed source theory arrows. -/
@[simp] theorem trans_sourceTheory (c : TotalComparison F h h') (d : TotalComparison F h' h'') :
    (c.trans d).val.source.theoryIso.hom =
      c.val.source.theoryIso.hom ≫ d.val.source.theoryIso.hom := rfl

/-- Composition retains the original composed target theory arrows. -/
@[simp] theorem trans_targetTheory (c : TotalComparison F h h') (d : TotalComparison F h' h'') :
    (c.trans d).val.target.theoryIso.hom =
      c.val.target.theoryIso.hom ≫ d.val.target.theoryIso.hom := rfl

/-- The composed source state contains the original pullback and actual κ inverse. -/
theorem trans_sourceState (c : TotalComparison F h h') (d : TotalComparison F h' h'') :
    (c.trans d).val.source.stateIso.hom =
      c.val.source.stateIso.hom ≫
        (F.map c.val.source.theoryIso.hom.op.toLoc).toFunctor.map d.val.source.stateIso.hom ≫
        (F.mapComp d.val.source.theoryIso.hom.op.toLoc
          c.val.source.theoryIso.hom.op.toLoc).inv.toNatTrans.app Z₀.fiber := by
  change (ofArrowIso (c.toArrowIso ≪≫ d.toArrowIso)).val.source.stateIso.hom = _
  rw [ofArrowIso_sourceStateHom]
  rfl

/-- The other composed state independently contains its original pullback and κ inverse. -/
theorem trans_targetState (c : TotalComparison F h h') (d : TotalComparison F h' h'') :
    (c.trans d).val.target.stateIso.hom =
      c.val.target.stateIso.hom ≫
        (F.map c.val.target.theoryIso.hom.op.toLoc).toFunctor.map d.val.target.stateIso.hom ≫
        (F.mapComp d.val.target.theoryIso.hom.op.toLoc
          c.val.target.theoryIso.hom.op.toLoc).inv.toNatTrans.app Z₁.fiber := by
  change (ofArrowIso (c.toArrowIso ≪≫ d.toArrowIso)).val.target.stateIso.hom = _
  rw [ofArrowIso_targetStateHom]
  rfl

end SHIGURE.SemanticChanges.TotalComparison
