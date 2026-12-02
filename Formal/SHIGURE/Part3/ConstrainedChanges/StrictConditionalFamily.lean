import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.EquivalentFiberFamily
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-! # The strict fixed-endpoint presentation as a family

Corollary 8.9 compares the actual conditional family with the expanded
presentation that retains the record and displays its chosen endpoint literally.
-/

universe b h u v i j k l s

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits SHIGURE.SemanticChanges

section StrictFiber

variable {C : Type u} [Groupoid.{v} C] {A : Type i} [Category.{j} A]
  (Φ : C ⥤ ChangeGroupoid A) (p : EndpointChoice) (a : ModelGroupoid A)

/-- The two functors in the strict endpoint equivalence are collapse and
expansion followed by replacement of the actual arrow at its selected end. -/
def strictEndpointPresentation :
    StrictEndpointFiber (CategoricalPullback.π₂ Φ (𝟭 _) ⋙ p.functor A) a ≌
      RecordEndpointFiber Φ p a where
  functor := (StrictEndpointProperty _ _).ι ⋙ collapseExpandedFiber Φ p a
  inverse := expandEndpointFiber Φ p a ⋙ strictifyExpandedFunctor Φ p a
  unitIso := NatIso.ofComponents (fun x => ObjectProperty.isoMk _
    ((expandedEndpointEquivalence Φ p a).unitIso.app x.obj ≪≫
      strictifyExpandedIso Φ p a ((expandEndpointFiber Φ p a).obj
        ((collapseExpandedFiber Φ p a).obj x.obj)))) (by
      intro x y f
      apply ObjectProperty.hom_ext
      let H := expandedEndpointEquivalence Φ p a
      have law := H.unitIso.hom.naturality f.hom
      change f.hom ≫ H.unitIso.hom.app y.obj ≫ _ = (H.unitIso.hom.app x.obj ≫ _) ≫ _
      dsimp only [Functor.id_map] at law
      rw [← Category.assoc, law]
      dsimp only [H, Functor.comp_map, ObjectProperty.ι_map, strictifyExpandedFunctor_map_hom]
      simp [Category.assoc]
      exact law)
  counitIso := NatIso.ofComponents (fun x =>
    (collapseExpandedFiber Φ p a).mapIso
        (strictifyExpandedIso Φ p a ((expandEndpointFiber Φ p a).obj x)).symm ≪≫
      (expandedEndpointEquivalence Φ p a).counitIso.app x) (by
      intro x y f
      let H := expandedEndpointEquivalence Φ p a
      have law := H.counitIso.hom.naturality f
      dsimp only [Functor.comp_map, ObjectProperty.ι_map, strictifyExpandedFunctor_map_hom]
      change _ ≫ ((collapseExpandedFiber Φ p a).map
          (strictifyExpandedIso Φ p a ((expandEndpointFiber Φ p a).obj y)).inv ≫
          H.counitIso.hom.app y) =
        ((collapseExpandedFiber Φ p a).map
          (strictifyExpandedIso Φ p a ((expandEndpointFiber Φ p a).obj x)).inv ≫
          H.counitIso.hom.app x) ≫ f
      simp only [Functor.map_comp, Category.assoc, Iso.map_hom_inv_id_assoc]
      exact congrArg (fun t => (collapseExpandedFiber Φ p a).map
        ((strictifyExpandedIso Φ p a ((expandEndpointFiber Φ p a).obj x)).inv) ≫ t) law)
  functor_unitIso_comp := by
    intro x
    let H := expandedEndpointEquivalence Φ p a
    have law := H.functor_unit_comp x.obj
    dsimp
    simp only [Functor.map_comp, Category.assoc, Iso.map_hom_inv_id_assoc]
    exact law

/-- Pull a discrete subset back along the constructed endpoint equivalence.
Both functors keep the subset value and act on its gluing by the actual counit. -/
def evaluatedPresentation {D : Type k} [Groupoid.{l} D] (e : D ≌ C)
    {E : Type s} (evaluation : C ⥤ Discrete E) (V : Set E) :
    EvaluatedFiber (e.functor ⋙ evaluation) V ≌ EvaluatedFiber evaluation V where
  functor := pullbackMap e.functor (𝟭 _) (𝟭 _) (Iso.refl _) (Iso.refl _)
  inverse := pullbackMap e.inverse (𝟭 _) (𝟭 _)
    (NatIso.ofComponents (fun x => evaluation.mapIso (e.counitIso.app x)) (by
      intros
      apply Subsingleton.elim)) (Iso.refl _)
  unitIso := NatIso.ofComponents
    (fun x => CategoricalPullback.mkIso (e.unitIso.app x.fst) (Iso.refl _) (by
      apply Subsingleton.elim)) (by
      intro x y f
      apply CategoricalPullback.hom_ext
      · exact e.unitIso.hom.naturality f.fst
      · apply Subsingleton.elim)
  counitIso := NatIso.ofComponents
    (fun x => CategoricalPullback.mkIso (e.counitIso.app x.fst) (Iso.refl _) (by
      apply Subsingleton.elim)) (by
      intro x y f
      apply CategoricalPullback.hom_ext
      · exact e.counitIso.hom.naturality f.fst
      · apply Subsingleton.elim)
  functor_unitIso_comp := by
    intro x
    apply CategoricalPullback.hom_ext
    · exact e.functor_unit_comp x.fst
    · apply Subsingleton.elim

end StrictFiber

variable {B : Type b} [Category.{h} B]
  (F : Pseudofunctor (LocallyDiscrete B) Cat.{v,u})

/-- The model comparison family retains the invertible semantic maps. -/
def modelComparisonFamily : Pseudofunctor (LocallyDiscrete B) Cat.{v,u} :=
  LocallyDiscrete.mkPseudofunctor (fun a => Cat.of (ModelGroupoid (F.obj ⟨a⟩)))
    (fun f => (F.map f.toLoc).toFunctor.core.toCatHom)
    (fun a => Cat.Hom.isoMk ((Cat.Hom.toNatIso (F.mapId ⟨a⟩)).core ≪≫ Functor.coreId _))
    (fun f g => Cat.Hom.isoMk ((Cat.Hom.toNatIso (F.mapComp f.toLoc g.toLoc)).core ≪≫
        Functor.coreComp (F.map f.toLoc).toFunctor (F.map g.toLoc).toFunctor))
    (by
      intro a b c d f g h
      have hc := F.map₂_associator f.toLoc g.toLoc h.toLoc
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      apply Core.hom_ext
      simpa [Functor.coreId, Functor.coreComp, Bicategory.Strict.associator_eqToIso,
        PrelaxFunctor.map₂_eqToHom] using congrArg (fun η => η.toNatTrans.app x.of) hc.symm) (by
      intro a b f
      have hc := F.map₂_left_unitor f.toLoc
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      apply Core.hom_ext
      simpa [Functor.coreId, Functor.coreComp, Bicategory.Strict.leftUnitor_eqToIso,
        PrelaxFunctor.map₂_eqToHom] using congrArg (fun η => η.toNatTrans.app x.of) hc.symm) (by
      intro a b f
      have hc := F.map₂_right_unitor f.toLoc
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      apply Core.hom_ext
      simpa [Functor.coreId, Functor.coreComp, Bicategory.Strict.rightUnitor_eqToIso,
        PrelaxFunctor.map₂_eqToHom] using congrArg (fun η => η.toNatTrans.app x.of) hc.symm)

/-- Source and target commute with the actual transport of semantic arrows. -/
def EndpointChoice.family (p : EndpointChoice) :
    FamilyComparison (changeFamily F) (modelComparisonFamily F) where
  app a := p.functor (F.obj ⟨a⟩)
  naturality f := by
    cases p with
    | source => exact eqToIso (mapChanges_source _)
    | target => exact eqToIso (mapChanges_target _)
  unit := by
    intro a x
    cases p <;> apply Core.hom_ext <;>
      simp [EndpointChoice.functor, changeFamily, modelComparisonFamily,
        mapChangesIso, mapChangesId, mapChangesComp, Functor.coreId, Functor.coreComp] <;> exact (Category.comp_id _).symm
  composition := by
    intro a b c f g x
    cases p <;> apply Core.hom_ext <;>
      simp [EndpointChoice.functor, changeFamily, modelComparisonFamily,
        mapChangesIso, mapChangesId, mapChangesComp, Functor.coreId, Functor.coreComp] <;> exact (Category.comp_id _).symm

variable {F} (Records : Pseudofunctor (LocallyDiscrete B) Cat.{j,i})
  [∀ a : B, IsGroupoid (Records.obj ⟨a⟩)]
  (Φ : FamilyComparison Records (changeFamily F)) (p : EndpointChoice)
  (fixed : FamilyComparison (terminalGroupoidFamily (B := B)) (modelComparisonFamily F))

/-- The record fibers inherit their groupoid structure from invertibility of all record maps. -/
local instance recordFiberGroupoid (a : B) : Groupoid (Records.obj ⟨a⟩) :=
  Groupoid.ofIsGroupoid

/-- Display the selected realization as the literal constant functor on the
singleton, with the originally specified base comparison at its unique object. -/
def fixedModelPoint :
    FamilyComparison (terminalGroupoidFamily (B := B)) (modelComparisonFamily F) where
  app a := (Functor.const _).obj ((fixed.app a).obj ⟨PUnit.unit⟩)
  naturality f := NatIso.ofComponents (fun _ => (fixed.naturality f).app ⟨PUnit.unit⟩) (by
    rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ k
    have hk : k = 𝟙 _ := by
      change (_ : (Discrete.mk PUnit.unit : Discrete PUnit) ⟶ _) = _
      exact Subsingleton.elim _ _
    subst k
    simp)
  unit := by
    rintro a ⟨⟨⟩⟩
    have law := fixed.unit a ⟨PUnit.unit⟩
    dsimp at law ⊢
    simpa using law
  composition := by
    rintro a b c f g ⟨⟨⟩⟩
    have law := fixed.composition f g ⟨PUnit.unit⟩
    dsimp at law ⊢
    simpa using law

variable (E : B ⥤ Type s) (V : Subfunctor E)
  (ev : FamilyComparison (endpointChangeFamily Records (modelComparisonFamily F)
    (Φ.comp (p.family F)) (fixedModelPoint fixed)) (discreteValueFamily E))

/-- The semantic family of equation (8.1), specialized at the actual
record-forgetful functor, chosen end and selected model. -/
abbrev semanticConditionalRecordFamily :=
  conditionalChangeFamily Records (modelComparisonFamily F) (Φ.comp (p.family F))
    (fixedModelPoint fixed) E V ev

/-- Strict objects retain the record, actual change, comparison, and the same
subset witness. Their endpoint identification is the identity. -/
abbrev StrictConditionalRecordFiber (a : B) :=
  EvaluatedFiber
    ((strictEndpointPresentation (Φ.app a) p ((fixed.app a).obj ⟨PUnit.unit⟩)).functor ⋙ ev.app a)
      (V.obj a)

/-- Evaluate and restore a strict conditional record using the constructed
two-stage equivalence, with no closure condition on admissible records. -/
def strictConditionalRecordEquivalence (a : B) :
    StrictConditionalRecordFiber Records Φ p fixed E V ev a ≌
      (semanticConditionalRecordFamily Records Φ p fixed E V ev).obj ⟨a⟩ :=
  evaluatedPresentation (strictEndpointPresentation (Φ.app a) p ((fixed.app a).obj ⟨PUnit.unit⟩))
    (ev.app a) (V.obj a)

/-- The strict presentation transports by collapsing the record, applying the
semantic conditional transport, then restoring a strict target representative. -/
def strictConditionalFamily :=
  equivalentFiberFamily (semanticConditionalRecordFamily Records Φ p fixed E V ev)
    (fun a => Cat.of (StrictConditionalRecordFiber Records Φ p fixed E V ev a))
    (strictConditionalRecordEquivalence Records Φ p fixed E V ev)

/-- The counit at the target compares strict transport followed by evaluation
with evaluation followed by the original conditional transport. -/
def strictConditionalEvaluation :
    FamilyComparison (strictConditionalFamily Records Φ p fixed E V ev)
      (semanticConditionalRecordFamily Records Φ p fixed E V ev) :=
  equivalentFiberEvaluation (semanticConditionalRecordFamily Records Φ p fixed E V ev)
    (fun a => Cat.of (StrictConditionalRecordFiber Records Φ p fixed E V ev a))
    (strictConditionalRecordEquivalence Records Φ p fixed E V ev)

/-- Restoration is pseudonatural for the same semantic unit and composition. -/
def strictConditionalRestoration :
    FamilyComparison (semanticConditionalRecordFamily Records Φ p fixed E V ev)
      (strictConditionalFamily Records Φ p fixed E V ev) :=
  equivalentFiberRestoration (semanticConditionalRecordFamily Records Φ p fixed E V ev)
    (fun a => Cat.of (StrictConditionalRecordFiber Records Φ p fixed E V ev a))
    (strictConditionalRecordEquivalence Records Φ p fixed E V ev)

/-- Restoring a strict representative retains the original admissible record. -/
theorem strictConditionalRestoration_record (a : B)
    (x : (semanticConditionalRecordFamily Records Φ p fixed E V ev).obj ⟨a⟩) :
    (((strictConditionalRestoration Records Φ p fixed E V ev).app a).obj x).fst.obj.fst.fst =
      x.fst.fst := rfl

section CoefficientModels

variable (T : CommAlgCat.{0} ℤ ⥤ Theory.{u}ᵒᵖ)

/-- A theory assignment on the full category of small commutative integer
algebras has the original Part I model category as each semantic fiber. -/
def coefficientModelSemantics :
    Pseudofunctor (LocallyDiscrete (CommAlgCat.{0} ℤ)) Cat.{u,u+1} :=
  (T ⋙ Theory.modelSemantics).toPseudoFunctor'

/-- The specialization retains the actual model objects and their original Hom types. -/
theorem coefficientModelSemantics_fiber (A : CommAlgCat.{0} ℤ) :
    (coefficientModelSemantics T).obj ⟨A⟩ = Cat.of (Model (T.obj A).unop) := rfl

/-- Equation (8.1) specialized directly to coefficient algebras and Part I
models, with their standard category instances and all coefficient arrows. -/
def coefficientModelConditionalEvaluation
    (H : Pseudofunctor (LocallyDiscrete (CommAlgCat.{0} ℤ)) Cat.{j,i})
    [∀ a : CommAlgCat.{0} ℤ, IsGroupoid (H.obj ⟨a⟩)]
    (forget : FamilyComparison H (changeFamily (coefficientModelSemantics T))) (p : EndpointChoice)
    (point : FamilyComparison (terminalGroupoidFamily (B := CommAlgCat.{0} ℤ))
      (modelComparisonFamily (coefficientModelSemantics T)))
    (values : CommAlgCat.{0} ℤ ⥤ Type s) (allowed : Subfunctor values)
    (read : FamilyComparison (endpointChangeFamily H (modelComparisonFamily (coefficientModelSemantics T))
      (forget.comp (p.family (coefficientModelSemantics T))) (fixedModelPoint point))
      (discreteValueFamily values)) :=
  strictConditionalEvaluation H forget p point values allowed read

end CoefficientModels

end SHIGURE.ConstrainedChanges
