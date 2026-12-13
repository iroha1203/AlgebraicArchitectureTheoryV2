import Formal.SHIGURE.Part3.SemanticChanges.TotalComparisonSquares
import Formal.SHIGURE.Part3.SemanticChanges.TotalEndpointRecoveredInverse

/-! # All comparison isomorphisms of theory-changing arrows

Theorem 7.6 identifies the two independent theory isomorphisms and the two
original-fiber state isomorphisms satisfying its two raw equations with every
isomorphism between the corresponding objects of the actual arrow category.
The original changes are arbitrary arrows; their invertibility is not required.

Implementation notes: the input is a subtype of independent endpoint data by
the two explicit component equations. `Arrow.isoMk` constructs the comparison,
and `Comma.leftIso` and `Comma.rightIso` recover its endpoints. The existing
classification of all total endpoint isomorphisms recovers state invertibility
in the original fibers. Taking the core then identifies the same data with the
entire hom type of the change groupoid.
-/

universe u v w z

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory

/-- Theorem 7.6's four independent comparisons satisfying exactly its two raw equations. -/
def TotalComparison {J : Type u} [Category.{v} J]
    (F : TheorySemantics.{u,v,w,z} J) {X₀ X₁ Y₀ Y₁ : TotalCategory F}
    (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁) :=
  {d : TotalComparisonData F X₀ X₁ Y₀ Y₁ // d.Square h h'}

namespace TotalComparison

variable {J : Type u} [Category.{v} J] {F : TheorySemantics.{u,v,w,z} J}
  {X₀ X₁ Y₀ Y₁ : TotalCategory F} {h : X₀ ⟶ X₁} {h' : Y₀ ⟶ Y₁}

/-- Theorem 7.6 extensionality rule. Once the endpoint data agree, proof irrelevance identifies the
witnesses for the theory and state squares. -/
@[ext] theorem ext {c d : TotalComparison F h h'} (hc : c.val = d.val) : c = d :=
  Subtype.ext hc

/-- Theorem 7.6 constructs a whole arrow isomorphism from the two raw component equations. -/
def toArrowIso (c : TotalComparison F h h') : Arrow.mk h ≅ Arrow.mk h' :=
  Arrow.isoMk c.val.source.toIso c.val.target.toIso
    ((c.val.square_iff h h').1 c.property)

/-- Theorem 7.6 source rule. Forming the arrow isomorphism packages the source theory and state data
as its left vertical isomorphism. -/
@[simp] theorem toArrowIso_sourceIso (c : TotalComparison F h h') :
    Comma.leftIso c.toArrowIso = c.val.source.toIso := by
  apply Iso.ext
  rfl

/-- Theorem 7.6 target rule. The independently chosen target theory and state data give the right
side of the packaged comparison square. -/
@[simp] theorem toArrowIso_targetIso (c : TotalComparison F h h') :
    Comma.rightIso c.toArrowIso = c.val.target.toIso := by
  apply Iso.ext
  rfl

/-- Theorem 7.6 base square accessor. Projecting the left side supplies the source theory map used
before the second interpretation. -/
@[simp] theorem toArrowIso_sourceTheoryHom (c : TotalComparison F h h') :
    c.toArrowIso.hom.left.base = c.val.source.theoryIso.hom := rfl

/-- Theorem 7.6 base square accessor. Projecting the right side supplies the target theory map used
after the first interpretation. -/
@[simp] theorem toArrowIso_targetTheoryHom (c : TotalComparison F h h') :
    c.toArrowIso.hom.right.base = c.val.target.theoryIso.hom := rfl

/-- Theorem 7.6 state square accessor. The left vertical arrow carries the source comparison into
the pullback along its theory isomorphism. -/
@[simp] theorem toArrowIso_sourceStateHom (c : TotalComparison F h h') :
    totalState F c.toArrowIso.hom.left = c.val.source.stateIso.hom := rfl

/-- Theorem 7.6 state square accessor. The right vertical arrow supplies the target comparison to
pull back along the first interpretation. -/
@[simp] theorem toArrowIso_targetStateHom (c : TotalComparison F h h') :
    totalState F c.toArrowIso.hom.right = c.val.target.stateIso.hom := rfl

/-- Recover all independent comparisons from any isomorphism of the original two arrows. -/
def ofArrowIso (e : Arrow.mk h ≅ Arrow.mk h') : TotalComparison F h h' := by
  let d : TotalComparisonData F X₀ X₁ Y₀ Y₁ :=
    ⟨TotalEndpointIso.ofIso (Comma.leftIso e), TotalEndpointIso.ofIso (Comma.rightIso e)⟩
  refine ⟨d, (d.square_iff h h').2 ?_⟩
  change (TotalEndpointIso.ofIso (Comma.leftIso e)).toIso.hom ≫ h' =
    h ≫ (TotalEndpointIso.ofIso (Comma.rightIso e)).toIso.hom
  rw [TotalEndpointIso.toIso_ofIso, TotalEndpointIso.toIso_ofIso]
  exact e.hom.w

/-- Theorem 7.6 source recovery. Apply endpoint decomposition to the entire left isomorphism of the
given arrow square to obtain the source data. -/
@[simp] theorem ofArrowIso_source (e : Arrow.mk h ≅ Arrow.mk h') :
    (ofArrowIso e).val.source = TotalEndpointIso.ofIso (Comma.leftIso e) := rfl

/-- Theorem 7.6 target recovery. Decompose the right isomorphism separately so the target data may
vary independently of the source. -/
@[simp] theorem ofArrowIso_target (e : Arrow.mk h ≅ Arrow.mk h') :
    (ofArrowIso e).val.target = TotalEndpointIso.ofIso (Comma.rightIso e) := rfl

/-- Theorem 7.6 theory recovery. Project the left endpoint through the total category's forgetful
functor to obtain both directions of the source theory comparison. -/
@[simp] theorem ofArrowIso_sourceTheoryIso (e : Arrow.mk h ≅ Arrow.mk h') :
    (ofArrowIso e).val.source.theoryIso =
      (Pseudofunctor.CoGrothendieck.forget F).mapIso (Comma.leftIso e) := rfl

/-- Theorem 7.6 theory recovery. The base functor on the right endpoint supplies the target theory
isomorphism used in the recovered interpretation square. -/
@[simp] theorem ofArrowIso_targetTheoryIso (e : Arrow.mk h ≅ Arrow.mk h') :
    (ofArrowIso e).val.target.theoryIso =
      (Pseudofunctor.CoGrothendieck.forget F).mapIso (Comma.rightIso e) := rfl

/-- Theorem 7.6 source state rule. Endpoint decomposition takes the left fiber map directly as the
forward component in the original source fiber. -/
@[simp] theorem ofArrowIso_sourceStateHom (e : Arrow.mk h ≅ Arrow.mk h') :
    (ofArrowIso e).val.source.stateIso.hom = e.hom.left.fiber :=
  TotalEndpointIso.ofIso_stateIso_hom (Comma.leftIso e)

/-- Theorem 7.6 target state rule. Recover the forward map from the right fiber component before
applying the interpretation pullback in the state equation. -/
@[simp] theorem ofArrowIso_targetStateHom (e : Arrow.mk h ≅ Arrow.mk h') :
    (ofArrowIso e).val.target.stateIso.hom = e.hom.right.fiber :=
  TotalEndpointIso.ofIso_stateIso_hom (Comma.rightIso e)

/-- Theorem 7.6 source inverse rule. Project the left side of the inverse square to select the
return interpretation for source state recovery. -/
@[simp] theorem ofArrowIso_sourceTheoryInv (e : Arrow.mk h ≅ Arrow.mk h') :
    (ofArrowIso e).val.source.theoryIso.inv = e.inv.left.base := rfl

/-- Theorem 7.6 target inverse rule. The right side of the inverse square determines the return
theory map for the target endpoint. -/
@[simp] theorem ofArrowIso_targetTheoryInv (e : Arrow.mk h ≅ Arrow.mk h') :
    (ofArrowIso e).val.target.theoryIso.inv = e.inv.right.base := rfl

/-- Theorem 7.6 source inverse formula. Pull the inverse left fiber map along the forward source
theory map and cancel the round trip using κ and η. -/
theorem ofArrowIso_sourceStateInv (e : Arrow.mk h ≅ Arrow.mk h') :
    (ofArrowIso e).val.source.stateIso.inv =
      (F.map e.hom.left.base.op.toLoc).toFunctor.map e.inv.left.fiber ≫
        (roundTripIso F
          ((Pseudofunctor.CoGrothendieck.forget F).mapIso (Comma.leftIso e))).hom.app
            X₀.fiber :=
  TotalEndpointIso.ofIso_stateIso_inv (Comma.leftIso e)

/-- Theorem 7.6 target inverse formula. The forward target theory map pulls the inverse right fiber
map into the target fiber, where κ and η remove the round trip. -/
theorem ofArrowIso_targetStateInv (e : Arrow.mk h ≅ Arrow.mk h') :
    (ofArrowIso e).val.target.stateIso.inv =
      (F.map e.hom.right.base.op.toLoc).toFunctor.map e.inv.right.fiber ≫
        (roundTripIso F
          ((Pseudofunctor.CoGrothendieck.forget F).mapIso (Comma.rightIso e))).hom.app
            X₁.fiber :=
  TotalEndpointIso.ofIso_stateIso_inv (Comma.rightIso e)

/-- Theorem 7.6 recovers both complete independent endpoint data after constructing a comparison. -/
@[simp] theorem ofArrowIso_toArrowIso (c : TotalComparison F h h') :
    ofArrowIso c.toArrowIso = c := by
  apply Subtype.ext
  apply TotalComparisonData.ext
  · change TotalEndpointIso.ofIso (Comma.leftIso c.toArrowIso) = c.val.source
    rw [toArrowIso_sourceIso, TotalEndpointIso.ofIso_toIso]
  · change TotalEndpointIso.ofIso (Comma.rightIso c.toArrowIso) = c.val.target
    rw [toArrowIso_targetIso, TotalEndpointIso.ofIso_toIso]

/-- Theorem 7.6 reconstructs every whole original arrow isomorphism from its components. -/
@[simp] theorem toArrowIso_ofArrowIso (e : Arrow.mk h ≅ Arrow.mk h') :
    (ofArrowIso e).toArrowIso = e := by
  apply Iso.ext
  apply Arrow.hom_ext
  · exact congrArg Iso.hom (TotalEndpointIso.toIso_ofIso (Comma.leftIso e))
  · exact congrArg Iso.hom (TotalEndpointIso.toIso_ofIso (Comma.rightIso e))

/-- The recovered raw theory and transported state equations hold for every arrow isomorphism. -/
theorem ofArrowIso_square (e : Arrow.mk h ≅ Arrow.mk h') :
    (ofArrowIso e).val.Square h h' := (ofArrowIso e).property

end TotalComparison

variable {J : Type u} [Category.{v} J] (F : TheorySemantics.{u,v,w,z} J)
  {X₀ X₁ Y₀ Y₁ : TotalCategory F}

/-- Theorem 7.6: the raw independent component comparisons classify all arrow isomorphisms. -/
def totalComparisonArrowIsoEquiv (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁) :
    TotalComparison F h h' ≃ (Arrow.mk h ≅ Arrow.mk h') where
  toFun := TotalComparison.toArrowIso
  invFun := TotalComparison.ofArrowIso
  left_inv := TotalComparison.ofArrowIso_toArrowIso
  right_inv := TotalComparison.toArrowIso_ofArrowIso

/-- Theorem 7.6: all raw comparisons are precisely all morphisms of the actual change groupoid. -/
def totalComparisonChangeHomEquiv (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁) :
    TotalComparison F h h' ≃
      (change (TotalCategory F) h ⟶ change (TotalCategory F) h') where
  toFun c := ⟨c.toArrowIso⟩
  invFun e := TotalComparison.ofArrowIso e.iso
  left_inv := TotalComparison.ofArrowIso_toArrowIso
  right_inv e := by
    apply CoreHom.ext
    exact TotalComparison.toArrowIso_ofArrowIso e.iso

/-- Theorem 7.6 forward comparison rule. Passing to the core in Construction 7.4 keeps the square
assembled from the two endpoint isomorphisms. -/
@[simp] theorem totalComparisonChangeHomEquiv_iso
    (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁) (c : TotalComparison F h h') :
    ((totalComparisonChangeHomEquiv F h h') c).iso = c.toArrowIso := rfl

/-- Theorem 7.6 inverse comparison rule. Read the isomorphism underlying a change groupoid morphism
to recover both theory and state comparisons by endpoint decomposition. -/
@[simp] theorem totalComparisonChangeHomEquiv_symm_apply
    (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁)
    (e : change (TotalCategory F) h ⟶ change (TotalCategory F) h') :
    (totalComparisonChangeHomEquiv F h h').symm e = TotalComparison.ofArrowIso e.iso := rfl

end SHIGURE.SemanticChanges
