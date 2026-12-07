import Formal.SHIGURE.Part3.SemanticChanges.NativeSetLiteralTotalComparisons

/-! # Native Set transport of actual total comparisons

Coefficient transport is the actual identity strong transformation in the
native Set row. Closed context inclusion acts on whole comparisons with
the existing native declaration restriction and its interchange.
-/

universe u j h b bh

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetTotalConsumers

open CategoryTheory Opposite SetTheory
open CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- The actual Set coefficient transformation induces a functor on the Part I total category. -/
def setLiteralCoefficientTotal (B : Type b) [Category.{bh} B] {R S : B} (v : R ⟶ S) :
    TotalModel.{u} ⥤ TotalModel.{u} :=
  Pseudofunctor.CoGrothendieck.map ((setCoefficientFamily B).map v.toLoc)

/-- The actual total coefficient functor is the identity on objects and full state maps. -/
theorem setLiteralCoefficientTotal_eq (B : Type b) [Category.{bh} B] {R S : B} (v : R ⟶ S) :
    setLiteralCoefficientTotal B v = 𝟭 TotalModel.{u} :=
  Pseudofunctor.CoGrothendieck.map_id_eq setTheorySemantics

/-- Natural identification of the actual coefficient transport of all changes, retaining the entire Hom. -/
def setLiteralCoefficientComparisonIso (B : Type b) [Category.{bh} B] {R S : B} (v : R ⟶ S) :
    mapChanges (setLiteralCoefficientTotal.{u} B v) ≅ 𝟭 (ChangeGroupoid TotalModel.{u}) :=
  mapChangesIso (eqToIso (setLiteralCoefficientTotal_eq B v)) ≪≫ mapChangesId TotalModel

/-- The coefficient image of a literal comparison is identified with the original whole comparison. -/
theorem literalTotalComparison_coefficient (B : Type b) [Category.{bh} B] {R S : B} (v : R ⟶ S)
    {K : Signature.{u}} {P Q : ClosedFixedTheory K} (f : P ⟶ Q) (D : Structure K)
    {C C' : LiteralMixed.ComparisonFixedModel f D} (e : C ≅ C') :
    (mapChanges (setLiteralCoefficientTotal B v)).map (literalTotalComparison f D e) ≫
        (setLiteralCoefficientComparisonIso B v).hom.app (literalTotal f D C').toCore =
      (setLiteralCoefficientComparisonIso B v).hom.app (literalTotal f D C).toCore ≫
        literalTotalComparison f D e :=
  (setLiteralCoefficientComparisonIso B v).hom.naturality (literalTotalComparison f D e)

section Context

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)

/-- The selected native Set row has its actual coefficient-change total functor. -/
def setContextCoefficientTotal (B : Type b) [Category.{bh} B] (U : D.ClosedContextFamily)
    {R S : B} (v : R ⟶ S) :
    TotalCategory (D.models U).toPseudoFunctor' ⥤ TotalCategory (D.models U).toPseudoFunctor' :=
  Pseudofunctor.CoGrothendieck.map ((D.setContextCoefficientFamily B U).map v.toLoc)

/-- Every actual selected native Set coefficient map retains the whole original total arrow. -/
theorem setContextCoefficientTotal_eq (B : Type b) [Category.{bh} B] (U : D.ClosedContextFamily)
    {R S : B} (v : R ⟶ S) :
    setContextCoefficientTotal D B U v = 𝟭 (TotalCategory (D.models U).toPseudoFunctor') :=
  Pseudofunctor.CoGrothendieck.map_id_eq (D.models U).toPseudoFunctor'

/-- The selected native coefficient action commutes with the actual supported context restriction. -/
theorem setContextCoefficientTotal_context (B : Type b) [Category.{bh} B]
    {U V : D.ClosedContextFamily} (inside : U ≤ V) {R S : B} (v : R ⟶ S) :
    D.contextModelRestriction inside ⋙ setContextCoefficientTotal D B U v =
      setContextCoefficientTotal D B V v ⋙ D.contextModelRestriction inside := by
  simp only [setContextCoefficientTotal_eq, Functor.comp_id, Functor.id_comp]

/-- Restrict both original changes and their actual invertible square along a supported native context inclusion. -/
def restrictComparison {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {X Y : RawChange D V}
    (g : TotalComparison (D.models V).toPseudoFunctor' (toArrow D V X).hom (toArrow D V Y).hom) :
    TotalComparison (D.models U).toPseudoFunctor'
      (toArrow D U (restrict D inside X)).hom (toArrow D U (restrict D inside Y)).hom :=
  TotalComparison.ofArrowIso
    (eqToIso (restrict_arrow D inside X) ≪≫
      (D.contextModelRestriction inside).mapArrow.mapIso g.toArrowIso ≪≫
      (eqToIso (restrict_arrow D inside Y)).symm)

/-- The original restricted primitive comparison reconstructs the whole actual context image. -/
theorem restrictComparison_whole {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {X Y : RawChange D V}
    (g : TotalComparison (D.models V).toPseudoFunctor' (toArrow D V X).hom (toArrow D V Y).hom) :
    (restrictComparison D inside g).toArrowIso =
      eqToIso (restrict_arrow D inside X) ≪≫
        (D.contextModelRestriction inside).mapArrow.mapIso g.toArrowIso ≪≫
        (eqToIso (restrict_arrow D inside Y)).symm :=
  TotalComparison.toArrowIso_ofArrowIso _

/-- The actual context image retains the restricted source comparison followed by its original χ. -/
theorem restrictComparison_source_state {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {X Y : RawChange D V}
    (g : TotalComparison (D.models V).toPseudoFunctor' (toArrow D V X).hom (toArrow D V Y).hom) :
    let a := g.toArrowIso.hom.left
    HEq ((D.contextModelRestriction inside).mapArrow.mapIso g.toArrowIso).hom.left.fiber
      ((DeclarationContext.Selected.modelRestriction (inside (toArrow D V X).left.base)).map
        a.fiber ≫
        (D.contextCoefficientFamily.interchange (homOfLE inside).op a.base).hom.app
          (toArrow D V Y).left.fiber) :=
  D.contextModelRestriction_state inside g.toArrowIso.hom.left

/-- The actual context image retains the restricted target comparison followed by its own original χ. -/
theorem restrictComparison_target_state {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {X Y : RawChange D V}
    (g : TotalComparison (D.models V).toPseudoFunctor' (toArrow D V X).hom (toArrow D V Y).hom) :
    let b := g.toArrowIso.hom.right
    HEq ((D.contextModelRestriction inside).mapArrow.mapIso g.toArrowIso).hom.right.fiber
      ((DeclarationContext.Selected.modelRestriction (inside (toArrow D V X).right.base)).map
        b.fiber ≫
        (D.contextCoefficientFamily.interchange (homOfLE inside).op b.base).hom.app
          (toArrow D V Y).right.fiber) :=
  D.contextModelRestriction_state inside g.toArrowIso.hom.right

end Context
end SHIGURE.SemanticChanges.NativeSetTotalConsumers
