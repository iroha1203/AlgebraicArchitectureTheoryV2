import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedCoefficientTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeRecordTransportCompletion
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNervePathsTransport

/-! # Native witnessed paths under coefficients and supported declarations

Section 8.4 uses the original native change groupoids of every semantic mode.
The original witness transformation constructs the admitted rule functor and
its readout square. Applying the existing two-fiber path construction retains
all vertices, original witnesses, their χ comparisons, and specified fixed α.

## Implementation notes

The semantic map below is a parameter only in the shared API. The actual-mode
entry points construct it from the existing native coefficient or supported
context family. Neither an admitted rule functor nor a readout isomorphism is
an input. Extra-rule closure and witness transformations are the original rule
data. No new condition is imposed on native state arrows.
-/

universe c hc d hd j hj b hb t ht u x i

noncomputable section

namespace SHIGURE.ConstrainedChanges.NativeDecoratedPaths

open CategoryTheory SHIGURE.SemanticChanges NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section OriginalRules

variable {C : Type c} [Category.{hc} C] {C' : Type d} [Category.{hd} C']
  (F : C ⥤ C')
  (J : Pseudofunctor (LocallyDiscrete (ChangeGroupoid C)ᵒᵖ) Cat.{hj,j})
  (J' : Pseudofunctor (LocallyDiscrete (ChangeGroupoid C')ᵒᵖ) Cat.{hj,j})
  (parameters : J ⟶ (mapChanges F).op.toPseudoFunctor.comp J')
  (extra : Records J → Prop) (extra' : Records J' → Prop)
  (keep : ∀ z, extra z → extra' ((recordMap (mapChanges F) J J' parameters).obj z))

/-- The original parameter action generates transport of every finite witnessed
path. The semantic readout comparison is constructed from its projection. -/
def map (n : ℕ) : GeneralChangePath (readout J extra) n ⥤
    GeneralChangePath (readout J' extra') n :=
  generalPathMap (readout J extra) (readout J' extra') F
    (admittedMap (mapChanges F) J J' parameters extra extra' keep)
    (readoutComparison F J J' parameters extra extra' keep) n

/-- Every original intermediate model is acted on by the actual native functor. -/
theorem map_vertex (n : ℕ) (p : GeneralChangePath (readout J extra) n)
    (q : Fin (n + 1)) :
    ((map F J J' parameters extra extra' keep n).obj p).vertex q =
      F.core.obj (p.vertex q) := rfl

/-- The transported edge contains the original witness transformed by its
specified primitive parameter component, at every position. -/
theorem map_edge_witness (n : ℕ) (p : GeneralChangePath (readout J extra) n)
    (q : Fin n) :
    (((map F J J' parameters extra extra' keep n).obj p).edge q).obj.of.fiber =
      (parameters.app ⟨Opposite.op (p.edge q).obj.of.base⟩).toFunctor.obj
        (p.edge q).obj.of.fiber := rfl

/-- The entire original native H survives the path action as its actual image;
no selected coordinate or chosen subset of state maps is used. -/
theorem map_edge_whole (n : ℕ) (p : GeneralChangePath (readout J extra) n)
    (q : Fin n) :
    ((readout J' extra').obj
      (((map F J J' parameters extra extra' keep n).obj p).edge q)).of.hom =
      F.map (((readout J extra).obj (p.edge q)).of.hom) := rfl

/-- All original vertex comparisons are mapped by the same native functor. -/
theorem map_comparison_vertex (n : ℕ)
    {p r : GeneralChangePath (readout J extra) n} (γ : p ⟶ r)
    (q : Fin (n + 1)) :
    ((map F J J' parameters extra extra' keep n).map γ).vertex q =
      F.core.map (γ.vertex q) := rfl

/-- Every original witness comparison retains exactly the original χ component
of its parameter transformation, including nonidentity comparisons. -/
theorem map_comparison_witness (n : ℕ)
    {p r : GeneralChangePath (readout J extra) n} (γ : p ⟶ r) (q : Fin n) :
    (((map F J J' parameters extra extra' keep n).map γ).edge q).hom.iso.hom.fiber =
      (parameters.app ⟨Opposite.op (p.edge q).obj.of.base⟩).toFunctor.map
        (γ.edge q).hom.iso.hom.fiber ≫
      (parameters.naturality (γ.edge q).hom.iso.hom.base.op.toLoc).hom.toNatTrans.app
        (r.edge q).obj.of.fiber := rfl

/-- The actual long composite is natural on all finite paths and all their
original witnessed comparisons, using the internally generated readout square. -/
theorem map_evaluate (n : ℕ) :
    Nonempty (map F J J' parameters extra extra' keep n ⋙
      generalPathEvaluate (readout J' extra') n ≅
      generalPathEvaluate (readout J extra) n ⋙ mapChanges F) :=
  generalPathMap_evaluate _ _ _ _ _ n

/-- Fixed stages use their entire supplied α and the actual fixed-object
comparison under the native coefficient or supported declaration action. -/
def fixedMap (n : ℕ) {I : Type i} (position : I → Fin (n + 1))
    (fixed : I → C) (fixed' : I → C') (δ : ∀ q, F.obj (fixed q) ≅ fixed' q) :
    GeneralFixedPath (readout J extra) n position fixed ⥤
      GeneralFixedPath (readout J' extra') n position fixed' :=
  generalFixedPathMap (readout J extra) (readout J' extra') F
    (admittedMap (mapChanges F) J J' parameters extra extra' keep)
    (readoutComparison F J J' parameters extra extra' keep) n position fixed fixed' δ

/-- The transported fixed identification is precisely F(α) followed by the
specified comparison with the new fixed object. -/
theorem fixedMap_alpha (n : ℕ) {I : Type i} (position : I → Fin (n + 1))
    (fixed : I → C) (fixed' : I → C') (δ : ∀ q, F.obj (fixed q) ≅ fixed' q)
    (p : GeneralFixedPath (readout J extra) n position fixed) (q : I) :
    generalFixedIdentification
      ((fixedMap F J J' parameters extra extra' keep n position fixed fixed' δ).obj p) q =
      F.mapIso (generalFixedIdentification p q) ≪≫ δ q :=
  generalFixedPathMap_identification _ _ _ _ _ _ _ _ _ _ p q

/-- All original fixed-data comparisons occur in the same composite-arrow
naturality square, at arbitrary path length. -/
theorem fixedMap_evaluate (n : ℕ) {I : Type i} (position : I → Fin (n + 1))
    (fixed : I → C) (fixed' : I → C') (δ : ∀ q, F.obj (fixed q) ≅ fixed' q) :
    Nonempty (fixedMap F J J' parameters extra extra' keep n position fixed fixed' δ ⋙
      generalFixedPathEvaluate (readout J' extra') n position fixed' ≅
      generalFixedPathEvaluate (readout J extra) n position fixed ⋙ mapChanges F) :=
  generalFixedPathMap_evaluate _ _ _ _ _ _ _ _ _ _

end OriginalRules

section NativeFamilies

variable {B : Type b} [Category.{hb} B] {I : Type t} [Category.{ht} I]
  (A : CoefficientTheoryFamily.{b,t,hb,ht,hc,c} B I) {R S : B} (f : R ⟶ S)

/-- Actual coefficient families, including supported contexts as their index,
construct their native path action from original rule and witness data. -/
def coefficientMap := map (totalCoefficientMap A f)

/-- The original full native state of every path edge retains the existing
coefficient extension followed by the native theory/coefficient χ itself. -/
theorem coefficientMap_edge_state
    (J : Pseudofunctor (LocallyDiscrete (ChangeGroupoid
      (TotalCategory (A.obj ⟨R⟩)))ᵒᵖ) Cat.{hj,j})
    (J' : Pseudofunctor (LocallyDiscrete (ChangeGroupoid
      (TotalCategory (A.obj ⟨S⟩)))ᵒᵖ) Cat.{hj,j})
    (parameters : J ⟶ (mapChanges (totalCoefficientMap A f)).op.toPseudoFunctor.comp J')
    (extra : Records J → Prop) (extra' : Records J' → Prop)
    (keep : ∀ z, extra z → extra' ((recordMap
      (mapChanges (totalCoefficientMap A f)) J J' parameters).obj z))
    (n : ℕ) (p : GeneralChangePath (readout J extra) n) (q : Fin n) :
    let H := ((readout J extra).obj (p.edge q)).of
    (((readout J' extra').obj
      (((coefficientMap A f J J' parameters extra extra' keep n).obj p).edge q)).of.hom).fiber =
      (A.coefficientChange f H.left.base).map H.hom.fiber ≫
        (A.interchange f H.hom.base).hom.app H.right.fiber := rfl

end NativeFamilies

section ActualModes

variable (k : Type u) [CommRing k] {R S : CommAlgCat.{u} k}

/-- Tensor scalar extension acts on all original theories, native H and witnesses. -/
def tensorCoefficients (f : R ⟶ S) := coefficientMap (tensorCoefficientTheory k) f

/-- Specified-domain scalar extension keeps every relation, domain and partial value. -/
def specifiedCoefficients (f : R ⟶ S) := coefficientMap (specifiedCoefficientTheory k) f

/-- Copying coefficients act on original locally split endpoints and arbitrary
native sheaf states; no splitting property is imposed on H. -/
def copyingCoefficients {X Y : AlgebraicGeometry.Scheme.{u}} (f : Y ⟶ X) :=
  coefficientMap copyingCoefficientTheory f.op

/-- Set coefficients retain all original Part I interpretations and state arrows. -/
def setCoefficients {L : Type b} [Category.{hb} L] {a b : L} (f : a ⟶ b) :=
  coefficientMap (setCoefficientFamily L) f

variable {K : Type t} [Category.{ht} K]

/-- Supported tensor declarations use their actual closed-context native family. -/
def tensorContexts {D : SHIGURE.SemanticChanges.TensorTheory.ChosenInterpretations k K}
    (A : SHIGURE.SemanticChanges.TensorTheory.ChosenIdentifications.{u,t,ht,x} D)
    {U V : SHIGURE.SemanticChanges.TensorTheory.ChosenContextFamily A} (inside : U ≤ V) (R : CommAlgCat.{u} k) :=
  coefficientMap (SHIGURE.SemanticChanges.TensorTheory.chosenContextFamily A R) (homOfLE inside).op

/-- Supported specified declarations retain the original submodule and partial-value diagrams. -/
def specifiedContexts (D : SHIGURE.SemanticChanges.TensorTheory.Specified.ChosenContextInterpretations.{u,t,ht,x} k K)
    {U V : D.ContextFamily} (inside : U ≤ V) (R : CommAlgCat.{u} k) :=
  coefficientMap (SHIGURE.SemanticChanges.TensorTheory.Specified.chosenContextFamily D R) (homOfLE inside).op

/-- Supported set declarations retain their original representative translations. -/
def setContexts (D : SetTheory.ChosenInterpretations.{u,t,ht,x} K)
    {U V : D.ClosedContextFamily} (inside : U ≤ V) :=
  coefficientMap D.contextCoefficientFamily (homOfLE inside).op

/-- Supported copying declarations use the original sheaf reduct at each scheme. -/
def copyingContexts (D : SetTheory.ChosenInterpretations.{u,t,ht,x} K)
    {U V : D.ClosedContextFamily} (inside : U ≤ V) (R : AlgebraicGeometry.Scheme.{u}ᵒᵖ) :=
  coefficientMap (D.copyingContextFamilyAt R) (homOfLE inside).op

end ActualModes

end SHIGURE.ConstrainedChanges.NativeDecoratedPaths
