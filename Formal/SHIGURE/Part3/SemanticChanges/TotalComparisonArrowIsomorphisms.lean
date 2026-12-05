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

/-- API for the raw comparison subtype: its independent endpoint data determine it. -/
@[ext] theorem ext {c d : TotalComparison F h h'} (hc : c.val = d.val) : c = d :=
  Subtype.ext hc

/-- Theorem 7.6 constructs a whole arrow isomorphism from the two raw component equations. -/
def toArrowIso (c : TotalComparison F h h') : Arrow.mk h ≅ Arrow.mk h' :=
  Arrow.isoMk c.val.source.toIso c.val.target.toIso
    ((c.val.square_iff h h').1 c.property)

/-- API for `toArrowIso`: its whole source isomorphism is the original independent comparison. -/
@[simp] theorem toArrowIso_sourceIso (c : TotalComparison F h h') :
    Comma.leftIso c.toArrowIso = c.val.source.toIso := by
  apply Iso.ext
  rfl

/-- API for `toArrowIso`: its whole target isomorphism is the original independent comparison. -/
@[simp] theorem toArrowIso_targetIso (c : TotalComparison F h h') :
    Comma.rightIso c.toArrowIso = c.val.target.toIso := by
  apply Iso.ext
  rfl

/-- API for `toArrowIso`: the original source theory hom is retained definitionally. -/
@[simp] theorem toArrowIso_sourceTheoryHom (c : TotalComparison F h h') :
    c.toArrowIso.hom.left.base = c.val.source.theoryIso.hom := rfl

/-- API for `toArrowIso`: the original target theory hom is retained definitionally. -/
@[simp] theorem toArrowIso_targetTheoryHom (c : TotalComparison F h h') :
    c.toArrowIso.hom.right.base = c.val.target.theoryIso.hom := rfl

/-- API for `toArrowIso`: the source state hom is in its original source fiber. -/
@[simp] theorem toArrowIso_sourceStateHom (c : TotalComparison F h h') :
    totalState F c.toArrowIso.hom.left = c.val.source.stateIso.hom := rfl

/-- API for `toArrowIso`: the target state hom is in its original target fiber. -/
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

/-- API for recovery: the source endpoint data come from the original whole source isomorphism. -/
@[simp] theorem ofArrowIso_source (e : Arrow.mk h ≅ Arrow.mk h') :
    (ofArrowIso e).val.source = TotalEndpointIso.ofIso (Comma.leftIso e) := rfl

/-- API for recovery: the target endpoint data come from the original whole target isomorphism. -/
@[simp] theorem ofArrowIso_target (e : Arrow.mk h ≅ Arrow.mk h') :
    (ofArrowIso e).val.target = TotalEndpointIso.ofIso (Comma.rightIso e) := rfl

/-- API for recovery: the whole source theory isomorphism is the actual base projection. -/
@[simp] theorem ofArrowIso_sourceTheoryIso (e : Arrow.mk h ≅ Arrow.mk h') :
    (ofArrowIso e).val.source.theoryIso =
      (Pseudofunctor.CoGrothendieck.forget F).mapIso (Comma.leftIso e) := rfl

/-- API for recovery: the whole target theory isomorphism is the actual base projection. -/
@[simp] theorem ofArrowIso_targetTheoryIso (e : Arrow.mk h ≅ Arrow.mk h') :
    (ofArrowIso e).val.target.theoryIso =
      (Pseudofunctor.CoGrothendieck.forget F).mapIso (Comma.rightIso e) := rfl

/-- API for recovery: the source state hom is the original total source arrow's state. -/
@[simp] theorem ofArrowIso_sourceStateHom (e : Arrow.mk h ≅ Arrow.mk h') :
    (ofArrowIso e).val.source.stateIso.hom = e.hom.left.fiber :=
  TotalEndpointIso.ofIso_stateIso_hom (Comma.leftIso e)

/-- API for recovery: the target state hom is the original total target arrow's state. -/
@[simp] theorem ofArrowIso_targetStateHom (e : Arrow.mk h ≅ Arrow.mk h') :
    (ofArrowIso e).val.target.stateIso.hom = e.hom.right.fiber :=
  TotalEndpointIso.ofIso_stateIso_hom (Comma.rightIso e)

/-- API for recovery: the source theory inverse is the original inverse square's base arrow. -/
@[simp] theorem ofArrowIso_sourceTheoryInv (e : Arrow.mk h ≅ Arrow.mk h') :
    (ofArrowIso e).val.source.theoryIso.inv = e.inv.left.base := rfl

/-- API for recovery: the target theory inverse is the original inverse square's base arrow. -/
@[simp] theorem ofArrowIso_targetTheoryInv (e : Arrow.mk h ≅ Arrow.mk h') :
    (ofArrowIso e).val.target.theoryIso.inv = e.inv.right.base := rfl

/-- API for recovery: the source state inverse uses the original inverse state and actual κ/η. -/
theorem ofArrowIso_sourceStateInv (e : Arrow.mk h ≅ Arrow.mk h') :
    (ofArrowIso e).val.source.stateIso.inv =
      (F.map e.hom.left.base.op.toLoc).toFunctor.map e.inv.left.fiber ≫
        (roundTripIso F
          ((Pseudofunctor.CoGrothendieck.forget F).mapIso (Comma.leftIso e))).hom.app
            X₀.fiber :=
  TotalEndpointIso.ofIso_stateIso_inv (Comma.leftIso e)

/-- API for recovery: the target state inverse uses the original inverse state and actual κ/η. -/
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

/-- API for the change-groupoid equivalence: its whole underlying isomorphism is `toArrowIso`. -/
@[simp] theorem totalComparisonChangeHomEquiv_iso
    (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁) (c : TotalComparison F h h') :
    ((totalComparisonChangeHomEquiv F h h') c).iso = c.toArrowIso := rfl

/-- API for inverse change-groupoid recovery: it reads the whole underlying square isomorphism. -/
@[simp] theorem totalComparisonChangeHomEquiv_symm_apply
    (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁)
    (e : change (TotalCategory F) h ⟶ change (TotalCategory F) h') :
    (totalComparisonChangeHomEquiv F h h').symm e = TotalComparison.ofArrowIso e.iso := rfl

end SHIGURE.SemanticChanges
