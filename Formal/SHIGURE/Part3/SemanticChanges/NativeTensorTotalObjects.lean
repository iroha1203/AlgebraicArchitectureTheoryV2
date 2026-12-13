import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorTransport
import Formal.SHIGURE.Part3.SemanticChanges.TensorChosenContextAdapter
import Formal.SHIGURE.Part3.SemanticChanges.SpecifiedChosenContextAdapter

/-! # Independent tensor mixed objects over all original theory indices

An actual theory functor, including a supported context restriction, selects
the native model categories and their existing quotient pullbacks. Objects
retain independent endpoints, the original theory arrow, and primitive linear
maps. The inverse reads every actual total arrow back into those original data.
-/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory

open CategoryTheory Opposite

variable {k : Type u} [CommRing k] {J : Type j} [Category.{h} J]

/-- Reindex the completed native tensor model functor without changing any map. -/
def mixedModels (E : J ⥤ Presentation k) (R : CommAlgCat.{u} k) : Jᵒᵖ ⥤ Cat :=
  E.op ⋙ nativeModels R

/-- The actual existing total-category semantics at the original theory indices. -/
abbrev mixedSemantics (E : J ⥤ Presentation k) (R : CommAlgCat.{u} k) :=
  (mixedModels E R).toPseudoFunctor'

/-- Original linear maps and primitive equations evaluated at the actual quotient theory arrow. -/
def IndexedPrimitiveMap (E : J ⥤ Presentation k) (R : CommAlgCat.{u} k)
    {i l : J} (v : i ⟶ l) (A : Models (E.obj i) R) (B : Models (E.obj l) R) :=
  {H : ∀ s, A.obj.carrier s →ₗ[R]
      (((mixedModels E R).map v.op).toFunctor.obj B).obj.carrier s //
    PrimitiveLinearPreserves A.obj (((mixedModels E R).map v.op).toFunctor.obj B).obj H}

namespace IndexedPrimitiveMap

variable {E : J ⥤ Presentation k} {R : CommAlgCat.{u} k} {i l : J} {v : i ⟶ l}
  {A : Models (E.obj i) R} {B : Models (E.obj l) R}

/-- The original linear equations construct the full native Law-model map. -/
def toModelHom (H : IndexedPrimitiveMap E R v A B) :
    A ⟶ ((mixedModels E R).map v.op).toFunctor.obj B :=
  ObjectProperty.homMk H.property.toHom

/-- Every native model map supplies its original linear family and both primitive equations. -/
def ofModelHom (f : A ⟶ ((mixedModels E R).map v.op).toFunctor.obj B) :
    IndexedPrimitiveMap E R v A B :=
  ⟨f.hom.onSort, ⟨f.hom.preservesTotal, f.hom.preservesQuantity⟩⟩

/-- The whole independent primitive family is recovered. -/
@[simp] theorem ofModelHom_toModelHom (H : IndexedPrimitiveMap E R v A B) :
    ofModelHom H.toModelHom = H := Subtype.ext rfl

/-- Theorem 7.6 tensor arrow helper. Extensionality on sort maps recovers a model morphism into the
indexed pullback from its primitive family. -/
@[simp] theorem toModelHom_ofModelHom
    (f : A ⟶ ((mixedModels E R).map v.op).toFunctor.obj B) :
    (ofModelHom f).toModelHom = f :=
  ObjectProperty.hom_ext _ (TensorStructure.Hom.ext rfl)

/-- The actual arrow retains each entire original linear carrier map. -/
@[simp] theorem toModelHom_onSort (H : IndexedPrimitiveMap E R v A B) (s) :
    H.toModelHom.hom.onSort s = H.val s := rfl

end IndexedPrimitiveMap

/-- Independent native endpoints and primitive maps, retaining the original translation index. -/
structure TotalMixedObject (E : J ⥤ Presentation k) (R : CommAlgCat.{u} k) where
  /-- The original source theory index. -/
  source : J
  /-- The independently chosen target theory index. -/
  target : J
  /-- The original permitted theory arrow. -/
  translation : source ⟶ target
  /-- An independent native source Law model. -/
  sourceModel : Models (E.obj source) R
  /-- An independent native target Law model. -/
  targetModel : Models (E.obj target) R
  /-- The original linear maps with their evaluated primitive equations. -/
  primitive : IndexedPrimitiveMap E R translation sourceModel targetModel

namespace TotalMixedObject

variable {E : J ⥤ Presentation k} {R : CommAlgCat.{u} k}

/-- The actual total source retains the original index and native model together. -/
def sourceTotal (X : TotalMixedObject E R) : TotalCategory (mixedSemantics E R) :=
  ⟨X.source, X.sourceModel⟩

/-- The actual total target retains its independent original index and native model. -/
def targetTotal (X : TotalMixedObject E R) : TotalCategory (mixedSemantics E R) :=
  ⟨X.target, X.targetModel⟩

/-- Evaluate the primitive equations into the actual total edge with its original index. -/
def edge (X : TotalMixedObject E R) : X.sourceTotal ⟶ X.targetTotal :=
  ⟨X.translation, X.primitive.toModelHom⟩

/-- Evaluate the independent mixed data in the existing whole arrow category. -/
def toArrow (X : TotalMixedObject E R) : Arrow (TotalCategory (mixedSemantics E R)) :=
  Arrow.mk X.edge

/-- Read every original total edge, including all of its primitive carrier maps. -/
def ofArrow (a : Arrow (TotalCategory (mixedSemantics E R))) : TotalMixedObject E R :=
  ⟨a.left.base, a.right.base, a.hom.base, a.left.fiber, a.right.fiber,
    IndexedPrimitiveMap.ofModelHom a.hom.fiber⟩

/-- The actual arrow is recovered whole, with no selected essential preimage. -/
@[simp] theorem toArrow_ofArrow (a : Arrow (TotalCategory (mixedSemantics E R))) :
    (ofArrow a).toArrow = a := by
  rcases a with ⟨⟨i, A⟩, ⟨l, B⟩, ⟨v, f⟩⟩
  change Arrow.mk (T := TotalCategory (mixedSemantics E R))
    (show (⟨i, A⟩ : TotalCategory (mixedSemantics E R)) ⟶ ⟨l, B⟩ from
      ⟨v, (IndexedPrimitiveMap.ofModelHom f).toModelHom⟩) = _
  rw [IndexedPrimitiveMap.toModelHom_ofModelHom]
  rfl

/-- All independent original indices, endpoints and raw maps survive the object round trip. -/
@[simp] theorem ofArrow_toArrow (X : TotalMixedObject E R) : ofArrow X.toArrow = X := by
  rcases X with ⟨i, l, v, A, B, H⟩
  change TotalMixedObject.mk i l v A B
    (IndexedPrimitiveMap.ofModelHom H.toModelHom) = _
  rw [IndexedPrimitiveMap.ofModelHom_toModelHom]

/-- The original mixed object data present every actual total arrow object. -/
def arrowEquiv (E : J ⥤ Presentation k) (R : CommAlgCat.{u} k) :
    TotalMixedObject E R ≃ Arrow (TotalCategory (mixedSemantics E R)) where
  toFun := toArrow
  invFun := ofArrow
  left_inv := ofArrow_toArrow
  right_inv := toArrow_ofArrow

/-- The complete original raw linear map is the actual total state's component. -/
@[simp] theorem edge_onSort (X : TotalMixedObject E R) (s) :
    X.edge.fiber.hom.onSort s = X.primitive.val s := rfl

end TotalMixedObject

namespace Specified

/-- The existing specified-domain model functor at the original theory indices. -/
def mixedModels (E : J ⥤ Presentation k) (R : CommAlgCat.{u} k) : Jᵒᵖ ⥤ Cat :=
  E.op ⋙ nativeModels R

/-- The completed native semantics, reindexed by the original permitted theories. -/
abbrev mixedSemantics (E : J ⥤ Presentation k) (R : CommAlgCat.{u} k) :=
  (mixedModels E R).toPseudoFunctor'

/-- The existing primitive linear and whole-submodule data at the evaluated theory arrow. -/
abbrev IndexedPrimitiveMap (E : J ⥤ Presentation k) (R : CommAlgCat.{u} k)
    {i l : J} (v : i ⟶ l) (A : Models (E.obj i) R) (B : Models (E.obj l) R) :=
  TensorDomainStructure.LinearArrow A.obj (((mixedModels E R).map v.op).toFunctor.obj B).obj

namespace IndexedPrimitiveMap

variable {E : J ⥤ Presentation k} {R : CommAlgCat.{u} k} {i l : J} {v : i ⟶ l}
  {A : Models (E.obj i) R} {B : Models (E.obj l) R}

/-- Whole-submodule conditions construct the native Law-model map. -/
def toModelHom (H : IndexedPrimitiveMap E R v A B) :
    A ⟶ ((mixedModels E R).map v.op).toFunctor.obj B :=
  ObjectProperty.homMk ((TensorDomainStructure.diagramHomEquiv _ _).symm H)

/-- Read the original linear maps, relation domains and partial values from every native map. -/
def ofModelHom (f : A ⟶ ((mixedModels E R).map v.op).toFunctor.obj B) :
    IndexedPrimitiveMap E R v A B :=
  TensorDomainStructure.diagramHomEquiv _ _ f.hom

/-- Every whole primitive linear/submodule record is recovered. -/
@[simp] theorem ofModelHom_toModelHom (H : IndexedPrimitiveMap E R v A B) :
    ofModelHom (toModelHom H) = H :=
  (TensorDomainStructure.diagramHomEquiv _ _).apply_symm_apply H

/-- The original entire native specified-domain arrow is recovered. -/
@[simp] theorem toModelHom_ofModelHom
    (f : A ⟶ ((mixedModels E R).map v.op).toFunctor.obj B) :
    toModelHom (ofModelHom f) = f :=
  ObjectProperty.hom_ext _ ((TensorDomainStructure.diagramHomEquiv _ _).symm_apply_apply f.hom)

end IndexedPrimitiveMap

/-- Independent actual specified-domain endpoints with the original index and primitive linear data. -/
structure TotalMixedObject (E : J ⥤ Presentation k) (R : CommAlgCat.{u} k) where
  /-- The original source index. -/
  source : J
  /-- The independent original target index. -/
  target : J
  /-- The original allowed theory arrow. -/
  translation : source ⟶ target
  /-- The independent native source model. -/
  sourceModel : Models (E.obj source) R
  /-- The independent native target model. -/
  targetModel : Models (E.obj target) R
  /-- All original linear maps, full relations, full domains and partial-value equations. -/
  primitive : IndexedPrimitiveMap E R translation sourceModel targetModel

namespace TotalMixedObject

variable {E : J ⥤ Presentation k} {R : CommAlgCat.{u} k}

/-- The original source becomes the same actual total object. -/
def sourceTotal (X : TotalMixedObject E R) : TotalCategory (mixedSemantics E R) :=
  ⟨X.source, X.sourceModel⟩

/-- The independent target becomes the same actual total object. -/
def targetTotal (X : TotalMixedObject E R) : TotalCategory (mixedSemantics E R) :=
  ⟨X.target, X.targetModel⟩

/-- Evaluate the primitive equations at the actual original theory index. -/
def edge (X : TotalMixedObject E R) : X.sourceTotal ⟶ X.targetTotal :=
  ⟨X.translation, IndexedPrimitiveMap.toModelHom X.primitive⟩

/-- Construction 7.4 specified object. Bundle the mixed edge with its two indexed models for
comparison in the total arrow category. -/
def toArrow (X : TotalMixedObject E R) : Arrow (TotalCategory (mixedSemantics E R)) :=
  Arrow.mk X.edge

/-- Recover the original independent indices, models and whole primitive linear record. -/
def ofArrow (a : Arrow (TotalCategory (mixedSemantics E R))) : TotalMixedObject E R :=
  ⟨a.left.base, a.right.base, a.hom.base, a.left.fiber, a.right.fiber,
    IndexedPrimitiveMap.ofModelHom a.hom.fiber⟩

/-- Theorem 7.6 specified recovery. Rebuilding the primitive map in its original fiber restores the
entire total arrow with both indices. -/
@[simp] theorem toArrow_ofArrow (a : Arrow (TotalCategory (mixedSemantics E R))) :
    (ofArrow a).toArrow = a := by
  rcases a with ⟨⟨i, A⟩, ⟨l, B⟩, ⟨v, f⟩⟩
  change Arrow.mk (T := TotalCategory (mixedSemantics E R))
    (show (⟨i, A⟩ : TotalCategory (mixedSemantics E R)) ⟶ ⟨l, B⟩ from
      ⟨v, IndexedPrimitiveMap.toModelHom (IndexedPrimitiveMap.ofModelHom f)⟩) = _
  rw [IndexedPrimitiveMap.toModelHom_ofModelHom]
  rfl

/-- All original primitive data survive the full mixed-object round trip. -/
@[simp] theorem ofArrow_toArrow (X : TotalMixedObject E R) : ofArrow X.toArrow = X := by
  rcases X with ⟨i, l, v, A, B, H⟩
  change TotalMixedObject.mk i l v A B
    (IndexedPrimitiveMap.ofModelHom (IndexedPrimitiveMap.toModelHom H)) = _
  rw [IndexedPrimitiveMap.ofModelHom_toModelHom]

/-- Every whole total arrow is presented by its independent original primitive data. -/
def arrowEquiv (E : J ⥤ Presentation k) (R : CommAlgCat.{u} k) :
    TotalMixedObject E R ≃ Arrow (TotalCategory (mixedSemantics E R)) where
  toFun := toArrow
  invFun := ofArrow
  left_inv := ofArrow_toArrow
  right_inv := toArrow_ofArrow

/-- Every original carrier map is the component of the actual total state map. -/
@[simp] theorem edge_onSort (X : TotalMixedObject E R) (s) :
    (X.edge.fiber.hom.val s).hom = X.primitive.underlying.onSort s := rfl

end TotalMixedObject
end Specified
end SHIGURE.SemanticChanges.TensorTheory

namespace SHIGURE.SemanticChanges.TheoryRows
open CategoryTheory Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans
universe bN bvN iN ivN jN jvN cN cvN

/-- A cartesian original state has its original native scalar-square component.
Reindexing, erasure of its endpoint transport, and reading the native component
are combined while all rows, coefficient maps, indices, and states are variables.
The result contains no intermediate assembled-interchange component. -/
theorem reindexed_cartesian_native_state
    {B : Type bN} [Category.{bvN} B] {I : Type iN} [Category.{ivN} I]
    {L : Type jN} [Category.{jvN} L]
    (A : TheoryRows.{bN,bvN,iN,ivN,cN,cvN} B Iᵒᵖ)
    (hu : ∀ R, A.UnitNatural R)
    (hc : ∀ {R S T : B} (b : R ⟶ S) (c : S ⟶ T), A.CompNatural b c)
    (K : L ⥤ I) {R S : B} (b : R ⟶ S) :
    let F : CoefficientTheoryFamily.{bN,jN,bvN,jvN,cvN,cN} B L :=
      (A.reindex K.op).assemble (A.reindex_unitNatural K.op hu)
        (A.reindex_compNatural K.op hc)
    ∀ {X Y : TotalCategory (F.obj (.mk R))} (H : X ⟶ Y)
      (e : X.fiber = (F.theoryPullback R H.base).obj Y.fiber)
      (_erased : H.fiber = eqToHom e)
      (q : (A.pull R (K.map H.base).op ≫ (A.coeff (op (K.obj X.base))).map b.toLoc).toFunctor =
        ((A.coeff (op (K.obj Y.base))).map b.toLoc ≫ A.pull S (K.map H.base).op).toFunctor),
      HEq ((Pseudofunctor.CoGrothendieck.map (F.map b.toLoc)).map H).fiber
        ((eqToIso q).hom.app Y.fiber) := by
  dsimp only
  intro X Y H e erased q
  let F : CoefficientTheoryFamily.{bN,jN,bvN,jvN,cvN,cN} B L :=
    (A.reindex K.op).assemble (A.reindex_unitNatural K.op hu)
      (A.reindex_compNatural K.op hc)
  have scalarRead : (F.coefficientChange b X.base).map H.fiber =
      eqToHom (congrArg (F.coefficientChange b X.base).obj e) :=
    (congrArg (F.coefficientChange b X.base).map erased).trans
      (eqToHom_map (F.coefficientChange b X.base) e)
  have state : HEq ((Pseudofunctor.CoGrothendieck.map (F.map b.toLoc)).map H).fiber
      ((F.coefficientChange b X.base).map H.fiber ≫
        (F.interchange b H.base).hom.app Y.fiber) := HEq.rfl
  have scalar : HEq ((Pseudofunctor.CoGrothendieck.map (F.map b.toLoc)).map H).fiber
      ((F.interchange b H.base).hom.app Y.fiber) :=
    state.trans ((heq_of_eq (congrArg
      (fun h => h ≫ (F.interchange b H.base).hom.app Y.fiber) scalarRead)).trans
      (eqToHom_comp_heq ((F.interchange b H.base).hom.app Y.fiber)
        (congrArg (F.coefficientChange b X.base).obj e)))
  have native : HEq ((F.interchange b H.base).hom.app Y.fiber)
      ((eqToIso q).hom.app Y.fiber) := by
    change HEq
      ((CoefficientTheoryFamily.interchange (A.assemble hu hc) b (K.map H.base)).hom.app Y.fiber)
      ((eqToIso q).hom.app Y.fiber)
    rw [readInterchange A hu hc b (K.map H.base)]
  exact scalar.trans native

end SHIGURE.SemanticChanges.TheoryRows
