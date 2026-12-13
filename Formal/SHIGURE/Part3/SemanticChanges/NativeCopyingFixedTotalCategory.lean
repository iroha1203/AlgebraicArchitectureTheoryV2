import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedHorizontalInverses

/-! # The actual total category with the prescribed original Copying reduct

## Implementation notes

The induced category retains the original fixed objects and their whole
native morphisms. A wide subcategory then selects the arrows preserving
the original shared names and carrier identities. A full subcategory on
these objects would still admit arrows that alter those data.
-/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory CopyingTheory

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)
  {K : Signature.{u}} {U : D.ClosedContextFamily} {R : Scheme.{u}ᵒᵖ}
  (names : SharedNames D U K)
  (data : SheafStructure K (Scheme.zariskiTopology.over R.unop))

/-- The actual chosen total objects with their independently specified
whole native shared reduct. -/
abbrev FixedTotal :=
  {A : TotalCategory (D.copyingModels U R).toPseudoFunctor' // HasFixedReduct D names data A}

namespace FixedTotal

/-- Induce the total Copying category on objects with the prescribed reduct before imposing the
arrow conditions of Construction 7.5. -/
private abbrev Ambient :=
  InducedCategory (TotalCategory (D.copyingModels U R).toPseudoFunctor')
    (Subtype.val : FixedTotal D names data → TotalCategory (D.copyingModels U R).toPseudoFunctor')

/-- Select ambient arrows preserving both the shared theory names and carrier identities required by
Construction 7.5. -/
private def condition : MorphismProperty (Ambient D names data) :=
  fun _ _ f => FixedHorizontal D names f.hom

/-- Use closure of the shared condition under identities and composition to form the fixed
subcategory of Setting 7.1. -/
private instance condition_multiplicative : (condition D names data).IsMultiplicative where
  id_mem A := FixedHorizontal.id D names A.val
  comp_mem _ _ hf hg := FixedHorizontal.comp D names hf hg

/-- View each fixed object in the induced category so the wide subcategory construction retains the
original objects of Setting 7.1. -/
private def includeAmbient (A : FixedTotal D names data) : Ambient D names data := A

/-- Use actual total identities and composition, with the original κ. -/
instance category : Category (FixedTotal D names data) :=
  InducedWideCategory.category (includeAmbient D names data) (condition D names data)

/-- The selected fixed models and arrows retain their exact original
objects and whole total maps in the native total category. -/
def forget : FixedTotal D names data ⥤ TotalCategory (D.copyingModels U R).toPseudoFunctor' where
  obj A := A.val
  map f := f.val.hom
  map_id _ := rfl
  map_comp _ _ := rfl

variable {D names data}

/-- The semantic fixed arrow is constructed from the actual allowed total
arrow and its original shared conditions. -/
def homMk {A B : FixedTotal D names data} (f : A.val ⟶ B.val)
    (kept : FixedHorizontal D names f) : A ⟶ B :=
  ⟨InducedCategory.homMk f, kept⟩

/-- A morphism of the fixed category satisfies the original horizontal conditions. -/
theorem fixed {A B : FixedTotal D names data} (f : A ⟶ B) :
    FixedHorizontal D names ((forget D names data).map f) := f.property

/-- The original whole native arrow determines the fixed category morphism. -/
theorem hom_ext {A B : FixedTotal D names data} {f g : A ⟶ B}
    (same : (forget D names data).map f = (forget D names data).map g) : f = g :=
  Subtype.ext (InducedCategory.hom_ext same)

/-- For the shared data of Construction 7.5, `hom_ext` lets us check equality of fixed copying maps
on the underlying total arrows. -/
instance : (forget D names data).Faithful where
  map_injective := hom_ext

/-- All original isomorphisms fixing the shared conditions lift to the
actual fixed category with the same whole forward and inverse arrows. -/
def liftIso {A B : FixedTotal D names data} (e : A.val ≅ B.val)
    (kept : FixedHorizontal D names e.hom) : A ≅ B where
  hom := homMk e.hom kept
  inv := homMk e.inv (FixedHorizontal.inv D names e kept)
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

/-- Forgetting the lifted isomorphism recovers the whole original isomorphism. -/
@[simp] theorem forget_mapIso_liftIso {A B : FixedTotal D names data} (e : A.val ≅ B.val)
    (kept : FixedHorizontal D names e.hom) :
    (forget D names data).mapIso (liftIso e kept) = e := by
  apply Iso.ext
  rfl

end FixedTotal

/-- The previously characterized native horizontal arrows are precisely
the Arrow objects in the actual fixed total category. -/
def fixedArrowCategoryEquiv :
    FixedArrow D names data ≃ Arrow (FixedTotal D names data) where
  toFun A := Arrow.mk
    (FixedTotal.homMk (A := ⟨A.arrow.left, A.leftFixed⟩) (B := ⟨A.arrow.right, A.rightFixed⟩)
      A.arrow.hom A.fixed)
  invFun A :=
    ⟨(FixedTotal.forget D names data).mapArrow.obj A, A.left.property, A.right.property,
      FixedTotal.fixed A.hom⟩
  left_inv A := by
    apply FixedArrow.ext
    exact Arrow.mk_eq _
  right_inv A := by
    rcases A with ⟨X, Y, f⟩
    rcases f with ⟨⟨g⟩, kept⟩
    rfl

/-- Theorem 7.6 on objects, between original primitive fixed data and all
actual native horizontal arrows of the fixed total category. -/
def fixedRawArrowCategoryEquiv :
    FixedRawChange D names data ≃ Arrow (FixedTotal D names data) :=
  (fixedRawArrowEquiv (D := D) (names := names) (data := data)).trans
    (fixedArrowCategoryEquiv D names data)

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
