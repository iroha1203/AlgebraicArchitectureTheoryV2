import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawStates

/-! # Carrier composition of original specified tensor states -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
open CategoryTheory Opposite TensorRealization SHIGURE.ConstrainedChanges
universe x

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) (U : A.ContextFamily)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((A.rep f).comp (RawShared.inclusion (names i))).program (RawShared.inclusion (names l)).program)
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (U.val i)).total (U.val l).total)
  (keptRelations : ∀ {i l : J} (f : i ⟶ l) r,
    (A.rep f).relation ((names i).val.onRel r) = (names l).val.onRel r)
  (keptPartials : ∀ {i l : J} (f : i ⟶ l) p,
    (A.rep f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p)
  (R : CommAlgCat.{u} k) (data : TensorDomainStructure.Diagrams R K)

local notation "Actual" => Total A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data
local notation "fixedRows" => rows A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data
local notation "State" f:max X:max Y:max =>
  RawState A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data f X Y

/-- Postcomposition by model equality leaves each carrier map unchanged up to retyping, simplifying
identity and composition in Theorem 7.7. -/
private theorem retypeCarrier {i : J} {X Y Z : Models A U names R data i}
    (f : X ⟶ Y) (eq : Y = Z) (s : (U.val i).selected.signature.SortType) :
    HEq (((f ≫ eqToHom eq).val.hom.val s).hom) ((f.val.hom.val s).hom) := by
  subst Z
  simp only [eqToHom_refl, Category.comp_id]
  rfl

/-- Theorem 7.7: the composite of two original independent states reads on
each carrier as `K_{u(s)} H_s`, with the existing comparison identifying
the successive and direct chosen target carriers. -/
theorem rawStateComposition_onSort {i l p : J} (f : i ⟶ l) (g : l ⟶ p)
    (X : Models A U names R data i) (Y : Models A U names R data l)
    (Z : Models A U names R data p) (H : State f X Y) (G : State g Y Z)
    (s : (U.val i).selected.signature.SortType) :
    let h : (⟨i, X⟩ : Actual) ⟶ ⟨l, Y⟩ :=
      ⟨f, rawStateEquiv A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data f X Y H⟩
    let q : (⟨l, Y⟩ : Actual) ⟶ ⟨p, Z⟩ :=
      ⟨g, rawStateEquiv A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data g Y Z G⟩
    let u := restrictRepresentative (A.rep f) (U.val i) (U.val l) (U.property.representative f)
    HEq (((h ≫ q).fiber.val.hom.val s).hom) ((G.val.val (u.program.onSort s)).comp (H.val.val s)) := by
  dsimp only
  let H' := rawStateEquiv A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data f X Y H
  let G' := rawStateEquiv A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data g Y Z G
  let F := fixedRows
  let intermediate := H' ≫ (F.map f.op).toFunctor.map G'
  let eqRows := (F.map_comp g.op f.op).symm
  let eqModels := congrArg (fun T => T.toFunctor.obj Z) eqRows
  change HEq (((H' ≫ (F.map f.op).toFunctor.map G' ≫
    (eqToHom eqRows).toNatTrans.app Z).val.hom.val s).hom) _
  rw [Cat.eqToHom_app, ← Category.assoc]
  exact retypeCarrier A U names R data intermediate eqModels s

/-- Theorem 7.7: the raw identity reads as the identity of every original
carrier under the actual chosen identity pullback comparison. -/
theorem rawStateIdentity_onSort {i : J} (X : Models A U names R data i)
    (s : (U.val i).selected.signature.SortType) :
    HEq (((totalState (Functor.toPseudoFunctor' fixedRows) (𝟙 (⟨i, X⟩ : Actual))).val.hom.val s).hom)
      (LinearMap.id : X.val.obj.carrier s →ₗ[R] X.val.obj.carrier s) := by
  let F := fixedRows
  let eqRows := (F.map_id (op i)).symm
  let eqModels := congrArg (fun T => T.toFunctor.obj X) eqRows
  change HEq (((((eqToHom eqRows).toNatTrans.app X).val).hom.val s).hom) _
  rw [Cat.eqToHom_app]
  simpa only [Category.id_comp] using
    retypeCarrier A U names R data (𝟙 X) eqModels s

end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
