import Formal.SHIGURE.Part3.SemanticChanges.CopyingPrimitiveModelMaps
import Formal.SHIGURE.Part3.SemanticChanges.CopyingPrimitiveMapExamples
import Formal.SHIGURE.Part2.Recovery.DeclarationRestriction
import Formal.SHIGURE.Part1.FixedModels

/-! # Literal fixed reducts and all copying primitive maps

A fixed copying model carries equality of its actual native sheaf reduct
with the specified structure. Morphisms retain the entire native arrow
and fix the prescribed carrier sheaves by the equality-induced identity.
The translated raw-map equivalence restricts to every such actual Hom.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.CopyingTheory
open AlgebraicGeometry CategoryTheory SHIGURE.Copying
variable {S T : Theory.{u}} {K : Signature.{u}} {X : Scheme.{u}}

/-- A native copying model with the specified whole primitive reduct. -/
structure FixedCopyingModel (names : Subsignature K S.signature)
    (data : SheafStructure K (Scheme.zariskiTopology.over X)) where
  /-- The independently lawful and locally split native model. -/
  model : Models S X
  /-- Its complete actual shared reduct equals the specified structure. -/
  fixed : restrictDeclarations names.val model.obj = data

namespace FixedCopyingModel
variable {names : Subsignature K S.signature}
  {data : SheafStructure K (Scheme.zariskiTopology.over X)}

/-- Literal reduct equality determines the actual shared carrier sheaf. -/
theorem carrier_eq (A : FixedCopyingModel names data) (s : K.SortType) :
    A.model.obj.carrier (names.val.onSort s) = data.carrier s :=
  congrArg (fun D => D.carrier s) A.fixed

/-- The whole sheaf map on every shared carrier is its transported identity. -/
def FixesCarriers (A B : FixedCopyingModel names data) (f : A.model ⟶ B.model) : Prop :=
  ∀ s, f.hom.onSort (names.val.onSort s) =
    eqToHom ((A.carrier_eq s).trans (B.carrier_eq s).symm)

/-- Retain fixed endpoints while using all original native model arrows. -/
private abbrev Ambient :=
  InducedCategory (Models S X)
    (FixedCopyingModel.model (names := names) (data := data))

/-- Select precisely the arrows that are identities on shared carrier sheaves. -/
private def condition : MorphismProperty (Ambient (names := names) (data := data)) :=
  fun A B f => FixesCarriers A B f.hom

/-- Shared carrier identities are closed under identity and composition. -/
private instance condition_multiplicative :
    (condition (names := names) (data := data)).IsMultiplicative where
  id_mem A := by intro s; rfl
  comp_mem f g hf hg := by
    intro s
    change f.hom.hom.onSort (names.val.onSort s) ≫
      g.hom.hom.onSort (names.val.onSort s) = _
    rw [hf s, hg s]
    exact eqToHom_trans _ _

/-- Place the original fixed endpoint into the induced native category. -/
private def includeAmbient (A : FixedCopyingModel names data) :
    Ambient (names := names) (data := data) := A

/-- All native arrows fixing the specified shared structure form the actual category. -/
instance category : Category (FixedCopyingModel names data) :=
  InducedWideCategory.category includeAmbient condition

/-- Every native arrow whose shared carrier components are the specified identities. -/
abbrev Hom (A B : FixedCopyingModel names data) := A ⟶ B

namespace Hom
variable {A B : FixedCopyingModel names data}

/-- Construct a fixed arrow from a whole native arrow and its shared identities. -/
def mk (f : A.model ⟶ B.model) (fixed : FixesCarriers A B f) : Hom A B :=
  ⟨InducedCategory.homMk f, fixed⟩

/-- Read the whole original copying model arrow. -/
def modelHom (f : Hom A B) : A.model ⟶ B.model := f.val.hom

/-- Each fixed arrow retains its actual shared-carrier identities. -/
theorem fixes (f : Hom A B) : FixesCarriers A B f.modelHom := f.property

/-- Equality of whole native arrows determines equality of fixed arrows. -/
@[ext] theorem ext {f g : Hom A B} (h : f.modelHom = g.modelHom) : f = g :=
  Subtype.ext (InducedCategory.hom_ext h)

/-- Normalize the underlying fixed identity to the original model identity. -/
@[simp] theorem modelHom_id (A : FixedCopyingModel names data) :
    (show Hom A A from 𝟙 A).modelHom = 𝟙 A.model := rfl

/-- Normalize the underlying fixed composite to the composite of underlying arrows. -/
@[simp] theorem modelHom_comp {C : FixedCopyingModel names data} (f : Hom A B) (g : Hom B C) :
    (show Hom A C from f ≫ g).modelHom = f.modelHom ≫ g.modelHom := rfl
end Hom

/-- Forget the fixed reduct and retain the original native objects and arrows. -/
def forget : FixedCopyingModel names data ⥤ Models S X where
  obj A := A.model
  map f := (show Hom _ _ from f).modelHom

/-- Forgetting fixed-carrier evidence retains and distinguishes every whole arrow. -/
instance forgetFaithful : (forget (names := names) (data := data)).Faithful where
  map_injective := Hom.ext
end FixedCopyingModel

variable (i : Interpretation S T) (names : Subsignature K S.signature)
  (data : SheafStructure K (Scheme.zariskiTopology.over X))
  (A : FixedCopyingModel names data) (B : Models T X)
  (fixedB : restrictDeclarations names.val ((pullback i X).obj B).obj = data)

/-- The target's literal reduct equality is endpoint data, rather than an
assumption that arbitrary interpretations preserve specified shared data. -/
def fixedPullbackEndpoint : FixedCopyingModel names data := ⟨(pullback i X).obj B, fixedB⟩

/-- Raw translated equations together with the exact shared carrier identities. -/
def FixedPrimitiveModelMap :=
  {H : PrimitiveModelMap i A.model B //
    ∀ s, H.val (names.val.onSort s) =
      eqToHom ((A.carrier_eq s).trans
        ((fixedPullbackEndpoint i names data B fixedB).carrier_eq s).symm)}

/-- Theorem 7.6 with fixed native sheaf reducts: every raw map and every
actual fixed Hom are recovered through the original whole-Hom equivalence. -/
def fixedPrimitiveHomEquiv : FixedPrimitiveModelMap i names data A B fixedB ≃
    (A ⟶ fixedPullbackEndpoint i names data B fixedB) where
  toFun H := FixedCopyingModel.Hom.mk H.val.toModelHom H.property
  invFun f := ⟨PrimitiveModelMap.ofModelHom (FixedCopyingModel.Hom.modelHom f),
    FixedCopyingModel.Hom.fixes f⟩
  left_inv H := Subtype.ext (PrimitiveModelMap.ofModelHom_toModelHom H.val)
  right_inv f := FixedCopyingModel.Hom.ext
    (PrimitiveModelMap.toModelHom_ofModelHom (FixedCopyingModel.Hom.modelHom f))

/-- The all-fixed-Hom correspondence keeps every original sheaf carrier arrow. -/
theorem fixedPrimitiveHomEquiv_onSort
    (H : FixedPrimitiveModelMap i names data A B fixedB) (s : S.signature.SortType) :
    (FixedCopyingModel.Hom.modelHom
      (fixedPrimitiveHomEquiv i names data A B fixedB H)).hom.onSort s = H.val.val s := rfl

/-- Neither endpoint or its original raw maps are replaced in the inverse round trip. -/
theorem fixedPrimitiveHomEquiv_raw_roundtrip
    (H : FixedPrimitiveModelMap i names data A B fixedB) :
    (fixedPrimitiveHomEquiv i names data A B fixedB).symm
      (fixedPrimitiveHomEquiv i names data A B fixedB H) = H :=
  (fixedPrimitiveHomEquiv i names data A B fixedB).symm_apply_apply H

/-- Every whole actual fixed native arrow is restored by reading and reconstructing it. -/
theorem fixedPrimitiveHomEquiv_hom_roundtrip
    (f : A ⟶ fixedPullbackEndpoint i names data B fixedB) :
    fixedPrimitiveHomEquiv i names data A B fixedB
      ((fixedPrimitiveHomEquiv i names data A B fixedB).symm f) = f :=
  (fixedPrimitiveHomEquiv i names data A B fixedB).apply_symm_apply f

namespace FixedExamples
open CopyingPrimitiveExamples

/-- The actual fixed vocabulary contains the value carrier once and no variable primitives. -/
private def valueSignature : Signature.{0} where
  SortType := PUnit
  Total := Empty
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity e := nomatch e
  relInputs e := nomatch e
  partialArity e := nomatch e
  quantityArity e := nomatch e

/-- Include the single shared value carrier in the original two-sort vocabulary. -/
private def valueNames : Subsignature valueSignature PrimitiveComparisonExamples.signature :=
  ⟨{ onSort := fun _ => true
     onTotal := fun e => nomatch e
     onRel := fun e => nomatch e
     onPartial := fun e => nomatch e
     onQuantity := fun e => nomatch e
     totalArity := fun e => nomatch e
     relInputs := fun e => nomatch e
     partialArity := fun e => nomatch e
     quantityArity := fun e => nomatch e },
    ⟨(fun (a b : PUnit) _ => by cases a; cases b; rfl),
      (fun (a _b : Empty) _ => Empty.elim a),
      (fun (a _b : Empty) _ => Empty.elim a),
      (fun (a _b : Empty) _ => Empty.elim a),
      (fun (a _b : Empty) _ => Empty.elim a)⟩⟩

/-- Equality of the shared carrier fixes this complete carrier-only reduct. -/
private theorem value_reduct_ext
    {J : GrothendieckTopology (Over base)} (D E : SheafStructure valueSignature J)
    (h : D.carrier = E.carrier) : D = E := by
  cases D with
  | mk dc dt dr dd dp dq =>
    cases E with
    | mk ec et er ed ep eq =>
      cases h
      have ht : dt = et := funext fun e => nomatch e
      cases ht
      have hr : dr = er := funext fun e => nomatch e
      cases hr
      have hd : dd = ed := funext fun e => nomatch e
      cases hd
      have hp : dp = ep := funext fun e => nomatch e
      cases hp
      have hq : dq = eq := funext fun e => nomatch e
      cases hq
      rfl

/-- The fixed data is a native sheaf structure, not a selected isomorphism class. -/
private def valueData := restrictDeclarations valueNames.val (endpoint false false).obj

/-- The independently chosen source has exactly the same shared primitive reduct. -/
private def fixedSource :
    FixedCopyingModel (S := PrimitiveComparisonExamples.theory) valueNames valueData :=
  ⟨endpoint true true, value_reduct_ext _ _ rfl⟩

/-- Identity pullback retains the target's literal shared reduct. -/
private theorem target_fixed :
    restrictDeclarations valueNames.val
      ((pullback (Interpretation.identity PrimitiveComparisonExamples.theory) base).obj
        (endpoint false false)).obj = valueData := by
  rw [identityTarget]
  rfl

/-- The noninjective raw comparison fixes the original entire value sheaf. -/
private def fixedPositive :
    FixedPrimitiveModelMap (Interpretation.identity PrimitiveComparisonExamples.theory)
      valueNames valueData fixedSource (endpoint false false) target_fixed :=
  ⟨positive, by
    intro s
    change positive.val true = _
    rw [positive_fixes_value]
    rfl⟩

/-- An actual fixed native arrow may collapse state sections while fixing
its literal shared value carrier. -/
theorem fixed_copying_positive_noninjective :
    let f := fixedPrimitiveHomEquiv
      (Interpretation.identity PrimitiveComparisonExamples.theory)
      valueNames valueData fixedSource (endpoint false false) target_fixed fixedPositive
    (FixedCopyingModel.Hom.modelHom f).hom.onSort true = 𝟙 _ ∧
      ¬ Function.Injective
        (((FixedCopyingModel.Hom.modelHom f).hom.onSort false).val.app
          (Opposite.op (Over.mk (𝟙 base)))) := by
  change positive.val true = 𝟙 _ ∧
    ¬ Function.Injective ((positive.val false).val.app (Opposite.op (Over.mk (𝟙 base))))
  exact ⟨positive_fixes_value, positive_state_not_injective⟩

/-- Collapsing only values is still a lawful native map: domains depend only on state. -/
private def valueCollapse :
    StructureMap (PrimitiveComparisonExamples.realization false false)
      (PrimitiveComparisonExamples.realization false false) where
  onSort := fun (s : Bool) => match s with
    | false => id
    | true => fun _ => false
  total_comm _ _ := rfl
  relation_mem _ _ held := held
  partial_mem _ _ held := held
  partial_comm _ _ := rfl
  quantity_comm _ _ := rfl

/-- The original target has exactly the same literal prescribed value reduct. -/
private def valueEndpoint :
    FixedCopyingModel (S := PrimitiveComparisonExamples.theory) valueNames valueData :=
  ⟨endpoint false false, rfl⟩

/-- This is an actual native sheaf model arrow before imposing the shared identity condition. -/
private def valueCollapseHom : valueEndpoint.model ⟶ valueEndpoint.model :=
  ObjectProperty.homMk (constantStructureMap base valueCollapse)

/-- A lawful whole native arrow can violate the fixed carrier condition:
its action on the actual constant true section changes the prescribed value. -/
theorem lawful_value_collapse_not_fixed :
    ¬ FixedCopyingModel.FixesCarriers valueEndpoint valueEndpoint valueCollapseHom := by
  letI : Nonempty base := inferInstanceAs (Nonempty (PrimeSpectrum ℤ))
  intro fixed
  have h := fixed PUnit.unit
  change constantCarrierMap base (fun _ : Bool => false) = 𝟙 (constantCarrier base Bool) at h
  have q := congrArg
    (fun z : constantCarrier base Bool ⟶ constantCarrier base Bool =>
      z.val.app (Opposite.op (Over.mk (𝟙 base)))
        (nativeState base (Over.mk (𝟙 base)) true)) h
  change nativeState base (Over.mk (𝟙 base)) false =
    nativeState base (Over.mk (𝟙 base)) true at q
  have bad := congrArg
    (fun a : LocallyConstant base Bool => a (Classical.choice inferInstance)) q
  change false = true at bad
  cases bad

end FixedExamples
end SHIGURE.SemanticChanges.CopyingTheory
