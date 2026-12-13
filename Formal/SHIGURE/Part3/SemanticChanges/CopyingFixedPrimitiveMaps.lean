import Formal.SHIGURE.Part3.SemanticChanges.CopyingPrimitiveModelMaps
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

/-- Theorem 7.6 copying accessor. Forget the fixed reduct condition to use the underlying sheaf
model morphism in primitive preservation equations. -/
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

end SHIGURE.SemanticChanges.CopyingTheory
