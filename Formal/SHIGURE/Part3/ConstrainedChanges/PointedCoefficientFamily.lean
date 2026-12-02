import Formal.SHIGURE.Part3.ConstrainedChanges.StrictConditionalFamily
import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor

/-! # A conditional family based at a single coefficient realization

Construction 8.8 fixes a realization over the coefficient ring. Its extension to every
algebra uses the original pseudofunctor on the structure morphism of that algebra.
The comparison for successive extensions is its given composition isomorphism.
-/

universe r k u v i j s

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory SHIGURE.SemanticChanges

variable {R : Type r} [CommRing R]

/-- The structure homomorphism from the coefficient algebra to an algebra over it. -/
def coefficientStructureMap (X : CommAlgCat.{r} R) : CommAlgCat.of R R ⟶ X :=
  CommAlgCat.ofHom (Algebra.ofId R X)

/-- Algebra homomorphisms preserve the distinguished structure homomorphism. -/
theorem coefficientStructureMap_comp {X Y : CommAlgCat.{r} R} (f : X ⟶ Y) :
    coefficientStructureMap X ≫ f = coefficientStructureMap Y := by
  ext

/-- The triangle for a coefficient extension as a locally discrete 1-cell equality. -/
private theorem coefficientStructureTriangle {X Y : CommAlgCat.{r} R} (f : X ⟶ Y) :
    (coefficientStructureMap X).toLoc ≫ f.toLoc = (coefficientStructureMap Y).toLoc :=
  congrArg (fun t => t.toLoc) (coefficientStructureMap_comp f)

variable (M : Pseudofunctor (LocallyDiscrete (CommAlgCat.{r} R)) Cat.{v,u})
  (a : M.obj ⟨CommAlgCat.of R R⟩)

/-- The realization comparison for a coefficient morphism is the original
composition comparison evaluated at the single specified realization. -/
def coefficientRealizationComparison {X Y : CommAlgCat.{r} R} (f : X ⟶ Y) :
    (M.map (coefficientStructureMap Y).toLoc).toFunctor.obj a ≅
      (M.map f.toLoc).toFunctor.obj ((M.map (coefficientStructureMap X).toLoc).toFunctor.obj a) :=
  (Cat.Hom.toNatIso (M.mapComp' (coefficientStructureMap X).toLoc f.toLoc
    (coefficientStructureMap Y).toLoc (coefficientStructureTriangle f))).app a

/-- A single realization extends coherently over all algebras of its coefficient ring. -/
def coefficientRealizationPoint :
    FamilyComparison (terminalGroupoidFamily (B := CommAlgCat.{r} R)) M where
  app X := (Functor.const _).obj ((M.map (coefficientStructureMap X).toLoc).toFunctor.obj a)
  naturality f := NatIso.ofComponents (fun _ => coefficientRealizationComparison M a f) (by
    intros
    simp)
  unit := by
    intro X x
    dsimp [coefficientRealizationComparison]
    rw [M.mapComp'_comp_id_hom]
    simp
  composition := by
    intro X Y Z f g x
    have law := M.mapComp'₀₁₃_hom_comp_whiskerLeft_mapComp'_hom
      (coefficientStructureMap X).toLoc f.toLoc g.toLoc (coefficientStructureMap Y).toLoc
      (f ≫ g).toLoc (coefficientStructureMap Z).toLoc
      (coefficientStructureTriangle f) rfl (coefficientStructureTriangle (f ≫ g))
    have app := congrArg (fun t => t.toNatTrans.app a) law
    have comp : M.mapComp' f.toLoc g.toLoc (f ≫ g).toLoc rfl = M.mapComp f.toLoc g.toLoc :=
      M.mapComp'_eq_mapComp f.toLoc g.toLoc
    rw [comp] at app
    dsimp [coefficientRealizationComparison] at app ⊢
    simpa only [Category.comp_id, Category.id_comp] using app

/-- The extended point at an algebra is the image under its structure map. -/
theorem coefficientRealizationPoint_component (X : CommAlgCat.{r} R) :
    ((coefficientRealizationPoint M a).app X).obj ⟨PUnit.unit⟩ =
      (M.map (coefficientStructureMap X).toLoc).toFunctor.obj a := rfl

/-- The point's naturality component retains the specified pseudofunctor comparison. -/
theorem coefficientRealizationPoint_naturality {X Y : CommAlgCat.{r} R} (f : X ⟶ Y) :
    ((coefficientRealizationPoint M a).naturality f).app ⟨PUnit.unit⟩ =
      coefficientRealizationComparison M a f := by
  apply Iso.ext
  rfl

/-- Over the coefficient ring the extended realization recovers the specified one
through the pseudofunctor's unit comparison. -/
def coefficientRealizationPoint_atBase :
    ((coefficientRealizationPoint M a).app (CommAlgCat.of R R)).obj ⟨PUnit.unit⟩ ≅ a :=
  (Cat.Hom.toNatIso (M.mapId' (coefficientStructureMap (CommAlgCat.of R R)).toLoc
    (by apply Discrete.ext; ext))).app a

/-- Restrict an original ring-indexed weak action to the coefficient algebras. -/
def restrictRingCoefficientFamily (F : Pseudofunctor (LocallyDiscrete CommRingCat.{r}) Cat.{v,u}) :
    Pseudofunctor (LocallyDiscrete (CommAlgCat.{r} R)) Cat.{v,u} :=
  (forget₂ (CommAlgCat.{r} R) CommRingCat.{r}).toPseudoFunctor.comp F

section GroundAlgebra

variable (K : Type k) [CommRing K] [Algebra K R]

/-- Forget part of the coefficient structure by composing with the fixed
ground-to-coefficient homomorphism. -/
def coefficientAlgebraRestriction : CommAlgCat.{r} R ⥤ CommAlgCat.{r} K where
  obj X := @CommAlgCat.of K _ X _ (Algebra.compHom X (algebraMap K R))
  map {X Y} f := by
    letI : Algebra K X := Algebra.compHom X (algebraMap K R)
    letI : Algebra K Y := Algebra.compHom Y (algebraMap K R)
    exact CommAlgCat.ofHom
      { f.hom.toRingHom with commutes' := fun t => f.hom.commutes (algebraMap K R t) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Restriction of a weak action on ground algebras by pseudofunctor composition. -/
def restrictGroundCoefficientFamily
    (F : Pseudofunctor (LocallyDiscrete (CommAlgCat.{r} K)) Cat.{v,u}) :
    Pseudofunctor (LocallyDiscrete (CommAlgCat.{r} R)) Cat.{v,u} :=
  (coefficientAlgebraRestriction (R := R) K).toPseudoFunctor.comp F

end GroundAlgebra

variable (F : Pseudofunctor (LocallyDiscrete (CommAlgCat.{r} R)) Cat.{v,u})
  (Records : Pseudofunctor (LocallyDiscrete (CommAlgCat.{r} R)) Cat.{j,i})
  [∀ X : CommAlgCat.{r} R, IsGroupoid (Records.obj ⟨X⟩)]
  (Φ : FamilyComparison Records (changeFamily F)) (p : EndpointChoice)
  (a₀ : ModelGroupoid (F.obj ⟨CommAlgCat.of R R⟩))

/-- The fixed endpoint family for either end of a record uses the point
constructed from its single coefficient realization. -/
abbrev pointedEndpointRecordFamily :=
  endpointChangeFamily Records (modelComparisonFamily F) (Φ.comp (p.family F))
    (fixedModelPoint (coefficientRealizationPoint (modelComparisonFamily F) a₀))

variable (E : CommAlgCat.{r} R ⥤ Type s) (V : Subfunctor E)
  (ev : FamilyComparison (pointedEndpointRecordFamily F Records Φ p a₀) (discreteValueFamily E))

/-- Impose the evaluation condition on the constructed fixed-endpoint family. -/
abbrev pointedConditionalRecordFamily :=
  semanticConditionalRecordFamily Records Φ p
    (coefficientRealizationPoint (modelComparisonFamily F) a₀) E V ev

/-- Evaluation of the strict conditional representatives at the constructed point. -/
def pointedStrictConditionalEvaluation :=
  strictConditionalEvaluation Records Φ p
    (coefficientRealizationPoint (modelComparisonFamily F) a₀) E V ev

/-- An assignment of Part I theories on arbitrary coefficient algebras
gives their original model categories and underlying transport functors. -/
def algebraCoefficientModelSemantics (T : CommAlgCat.{r} R ⥤ Theory.{u}ᵒᵖ) :=
  (T ⋙ Theory.modelSemantics).toPseudoFunctor'

/-- At the coefficient ring, a point in the native semantic family is a
Part I model of the assigned theory. -/
theorem algebraCoefficientModelSemantics_atBase (T : CommAlgCat.{r} R ⥤ Theory.{u}ᵒᵖ) :
    (modelComparisonFamily (algebraCoefficientModelSemantics T)).obj ⟨CommAlgCat.of R R⟩ =
      Cat.of (ModelGroupoid (Model (T.obj (CommAlgCat.of R R)).unop)) := rfl

end SHIGURE.ConstrainedChanges
