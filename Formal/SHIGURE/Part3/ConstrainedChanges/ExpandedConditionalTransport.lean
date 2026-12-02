import Formal.SHIGURE.Part3.ConstrainedChanges.ExpandedEndpointTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.AdmissibleRuleExamples

/-! # Coherent strict transport of the independently displayed change

Corollary 8.9 compares componentwise transport followed by endpoint replacement
with transport through the original record fiber. Evaluation keeps the chosen identification.
-/

universe b h u v i j s

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits SHIGURE.SemanticChanges

section StrictFiber

variable {C : Type i} [Groupoid.{j} C] {A : Type u} [Category.{v} A]
  (Φ : C ⥤ ChangeGroupoid A) (p : EndpointChoice) (a : ModelGroupoid A)

/-- Inclusion of strict expanded objects has the actual change replacement as inverse. -/
def strictExpandedInclusionEquivalence :
    StrictEndpointFiber (CategoricalPullback.π₂ Φ (𝟭 _) ⋙ p.functor A) a ≌
      ExpandedEndpointFiber Φ p a where
  functor := (StrictEndpointProperty _ _).ι
  inverse := strictifyExpandedFunctor Φ p a
  unitIso := NatIso.ofComponents (fun x =>
    ObjectProperty.isoMk _ (strictifyExpandedIso Φ p a x.obj)) (by
      intro x y k
      apply ObjectProperty.hom_ext
      change k.hom ≫ _ = _ ≫ ((strictifyExpandedFunctor Φ p a).map k.hom).hom
      rw [strictifyExpandedFunctor_map_hom]
      simp)
  counitIso := NatIso.ofComponents (fun x => (strictifyExpandedIso Φ p a x).symm) (by
    intro x y k
    change ((strictifyExpandedFunctor Φ p a).map k).hom ≫ _ = _ ≫ k
    rw [strictifyExpandedFunctor_map_hom]
    simp)
  functor_unitIso_comp := by intro x; exact (strictifyExpandedIso Φ p a x.obj).hom_inv_id

end StrictFiber

section Transport

variable {B : Type b} [Category.{h} B]
  {F : Pseudofunctor (LocallyDiscrete B) Cat.{v,u}}
  (Records : Pseudofunctor (LocallyDiscrete B) Cat.{j,i}) [∀ a : B, IsGroupoid (Records.obj ⟨a⟩)]
  (Φ : FamilyComparison Records (changeFamily F)) (p : EndpointChoice)
  (fixed : FamilyComparison (terminalGroupoidFamily (B := B)) (modelComparisonFamily F))
  (E : B ⥤ Type s) (V : Subfunctor E)
  (ev : FamilyComparison (endpointChangeFamily Records (modelComparisonFamily F)
    (Φ.comp (p.family F)) (fixedModelPoint fixed)) (discreteValueFamily E))

attribute [local instance] recordFiberGroupoid

/-- The expanded family evaluated on the original record with its composite identification. -/
abbrev expandedEvaluatedFamily :=
  twoPullbackFamily (expandedEndpointFamily Records Φ p fixed) (discreteValueFamily V.toFunctor)
    (discreteValueFamily E) ((collapseExpandedEndpointComparison Records Φ p fixed).comp ev)
    (FamilyComparison.ofStrong (discreteValueTransformation V.ι))

/-- A comparison in a discrete evaluation fiber is determined by its endpoints. -/
private theorem valueHomExt {α : Type s} {x y : Discrete α} (f g : x ⟶ y) : f = g :=
  Subsingleton.elim _ _

/-- Collapse of the displayed change preserves the evaluation value and all base comparisons. -/
def collapseExpandedConditionalComparison :
    FamilyComparison (expandedEvaluatedFamily Records Φ p fixed E V ev)
      (semanticConditionalRecordFamily Records Φ p fixed E V ev) where
  app X := (evaluatedPresentation
    (expandedEndpointEquivalence (Φ.app X) p ((fixed.app X).obj ⟨PUnit.unit⟩))
    (ev.app X) (V.obj X)).functor
  naturality {X Y} f := NatIso.ofComponents (fun x => CategoricalPullback.mkIso
    (((collapseExpandedEndpointComparison Records Φ p fixed).naturality f).app x.fst)
    (Iso.refl _) (valueHomExt (α := E.obj Y) _ _)) (by
      intro x y k
      apply CategoricalPullback.hom_ext
      · exact ((collapseExpandedEndpointComparison Records Φ p fixed).naturality f).hom.naturality k.fst
      · exact valueHomExt (α := V.obj Y) _ _)
  unit := by
    intro X x
    apply CategoricalPullback.hom_ext
    · exact (collapseExpandedEndpointComparison Records Φ p fixed).unit X x.fst
    · exact valueHomExt (α := V.obj X) _ _
  composition := by
    intro X Y Z f g x
    apply CategoricalPullback.hom_ext
    · exact (collapseExpandedEndpointComparison Records Φ p fixed).composition f g x.fst
    · exact valueHomExt (α := V.obj Z) _ _

/-- Including and strictly replacing the displayed change preserves the subset witness. -/
def strictExpandedConditionalEquivalence (X : B) :
    StrictConditionalRecordFiber Records Φ p fixed E V ev X ≌
      (expandedEvaluatedFamily Records Φ p fixed E V ev).obj ⟨X⟩ :=
  evaluatedPresentation
    (strictExpandedInclusionEquivalence (Φ.app X) p ((fixed.app X).obj ⟨PUnit.unit⟩))
    ((collapseExpandedEndpointComparison Records Φ p fixed).app X ⋙ ev.app X) (V.obj X)

/-- Transport the strict object componentwise, then replace only its selected endpoint. -/
def componentwiseStrictFamily :=
  equivalentFiberFamily (expandedEvaluatedFamily Records Φ p fixed E V ev)
    (fun X => Cat.of (StrictConditionalRecordFiber Records Φ p fixed E V ev X))
    (strictExpandedConditionalEquivalence Records Φ p fixed E V ev)

/-- The retained record after direct strictification is exactly its given base transport. -/
theorem componentwiseStrictFamily_record {X Y : B} (f : X ⟶ Y)
    (x : StrictConditionalRecordFiber Records Φ p fixed E V ev X) :
    (((componentwiseStrictFamily Records Φ p fixed E V ev).map f.toLoc).toFunctor.obj x).fst.obj.fst.fst =
      (Records.map f.toLoc).toFunctor.obj x.fst.obj.fst.fst := rfl

/-- The subset value follows its given base map even for identification-dependent evaluations. -/
theorem componentwiseStrictFamily_value {X Y : B} (f : X ⟶ Y)
    (x : StrictConditionalRecordFiber Records Φ p fixed E V ev X) :
    (((componentwiseStrictFamily Records Φ p fixed E V ev).map f.toLoc).toFunctor.obj x).snd.as.val =
      E.map f x.snd.as.val := rfl

/-- The direct strict map uses the actual transported change before the endpoint replacement. -/
theorem componentwiseStrictFamily_change {X Y : B} (f : X ⟶ Y)
    (x : StrictConditionalRecordFiber Records Φ p fixed E V ev X) :
    let y := ((expandedEndpointFamily Records Φ p fixed).map f.toLoc).toFunctor.obj x.fst.obj
    (((componentwiseStrictFamily Records Φ p fixed E V ev).map f.toLoc).toFunctor.obj x).fst.obj.fst.snd =
      strictifyChange p ((fixed.app Y).obj ⟨PUnit.unit⟩)
        (expandedActualFiber (Φ.app Y) p ((fixed.app Y).obj ⟨PUnit.unit⟩) y) := rfl

/-- Comparison through the original conditional records, with both coherence laws inherited
from expanded transport, collapse, and restoration. -/
def strictTransportThroughRecords :
    FamilyComparison (componentwiseStrictFamily Records Φ p fixed E V ev)
      (strictConditionalFamily Records Φ p fixed E V ev) :=
  (((equivalentFiberEvaluation (expandedEvaluatedFamily Records Φ p fixed E V ev)
    (fun X => Cat.of (StrictConditionalRecordFiber Records Φ p fixed E V ev X))
    (strictExpandedConditionalEquivalence Records Φ p fixed E V ev)).comp
      (collapseExpandedConditionalComparison Records Φ p fixed E V ev)).comp
      (strictConditionalRestoration Records Φ p fixed E V ev))

/-- Each component of the coherent comparison is canonically the identity of the strict fiber. -/
def strictTransportThroughRecordsComponent (X : B) :
    (strictTransportThroughRecords Records Φ p fixed E V ev).app X ≅ 𝟭 _ :=
  NatIso.ofComponents (fun x =>
    (strictConditionalRecordEquivalence Records Φ p fixed E V ev X).unitIso.symm.app x) (by
      intro x y k
      exact (strictConditionalRecordEquivalence Records Φ p fixed E V ev X).unitIso.inv.naturality k)

/-- The original comparison square conjugated by the two fiberwise isomorphisms. -/
private def changedNaturality
    {S : Pseudofunctor (LocallyDiscrete B) Cat.{v,u}}
    {T : Pseudofunctor (LocallyDiscrete B) Cat.{j,i}} (α : FamilyComparison S T)
    {A : ∀ X : B, S.obj ⟨X⟩ ⥤ T.obj ⟨X⟩} (τ : ∀ X, α.app X ≅ A X) {X Y : B} (f : X ⟶ Y) :
    (S.map f.toLoc).toFunctor ⋙ A Y ≅ A X ⋙ (T.map f.toLoc).toFunctor :=
  Functor.isoWhiskerLeft _ (τ Y).symm ≪≫ α.naturality f ≪≫ Functor.isoWhiskerRight (τ X) _

/-- The component is the inverse target change, the original square, and the transported source change. -/
private theorem changedNaturality_hom_app
    {S : Pseudofunctor (LocallyDiscrete B) Cat.{v,u}}
    {T : Pseudofunctor (LocallyDiscrete B) Cat.{j,i}} (α : FamilyComparison S T)
    {A : ∀ X : B, S.obj ⟨X⟩ ⥤ T.obj ⟨X⟩} (τ : ∀ X, α.app X ≅ A X) {X Y : B} (f : X ⟶ Y)
    (x : S.obj ⟨X⟩) :
    (changedNaturality α τ f).hom.app x =
      (τ Y).inv.app ((S.map f.toLoc).toFunctor.obj x) ≫ (α.naturality f).hom.app x ≫
        (T.map f.toLoc).toFunctor.map ((τ X).hom.app x) := rfl

/-- Conjugate a coherent family comparison by specified fiberwise natural isomorphisms. -/
def FamilyComparison.changeApp
    {S : Pseudofunctor (LocallyDiscrete B) Cat.{v,u}}
    {T : Pseudofunctor (LocallyDiscrete B) Cat.{j,i}} (α : FamilyComparison S T)
    (newApp : ∀ X : B, S.obj ⟨X⟩ ⥤ T.obj ⟨X⟩) (τ : ∀ X, α.app X ≅ newApp X) :
    FamilyComparison S T where
  app := newApp
  naturality f := changedNaturality α τ f
  unit := by
    intro X x
    let u := (Cat.Hom.toNatIso (S.mapId ⟨X⟩)).hom.app x
    let v := (Cat.Hom.toNatIso (T.mapId ⟨X⟩)).hom
    have n : (T.map (𝟙 X).toLoc).toFunctor.map ((τ X).hom.app x) ≫
        v.app ((newApp X).obj x) = v.app ((α.app X).obj x) ≫ (τ X).hom.app x :=
      v.naturality _
    have t : (α.app X).map u ≫ (τ X).hom.app x =
        (τ X).hom.app ((S.map (𝟙 X).toLoc).toFunctor.obj x) ≫ (newApp X).map u :=
      (τ X).hom.naturality u
    have old : (α.naturality (𝟙 X)).hom.app x ≫ v.app ((α.app X).obj x) = (α.app X).map u :=
      α.unit X x
    change (changedNaturality α τ (𝟙 X)).hom.app x ≫ v.app ((newApp X).obj x) = (newApp X).map u
    rw [changedNaturality_hom_app, Category.assoc, Category.assoc, n,
      ← Category.assoc ((α.naturality _).hom.app x), old, t, Iso.inv_hom_id_app_assoc]
  composition := by
    intro X Y Z f g x
    let u := (Cat.Hom.toNatIso (S.mapComp f.toLoc g.toLoc)).hom.app x
    let v := (Cat.Hom.toNatIso (T.mapComp f.toLoc g.toLoc)).hom
    let y := (S.map f.toLoc).toFunctor.obj x
    let G := (T.map g.toLoc).toFunctor
    have n : (T.map (f ≫ g).toLoc).toFunctor.map ((τ X).hom.app x) ≫ v.app ((newApp X).obj x) =
        v.app ((α.app X).obj x) ≫ G.map ((T.map f.toLoc).toFunctor.map ((τ X).hom.app x)) :=
      v.naturality _
    have t : (newApp Z).map u ≫ (τ Z).inv.app ((S.map g.toLoc).toFunctor.obj y) =
        (τ Z).inv.app ((S.map (f ≫ g).toLoc).toFunctor.obj x) ≫ (α.app Z).map u :=
      (τ Z).inv.naturality u
    have old : (α.naturality (f ≫ g)).hom.app x ≫ v.app ((α.app X).obj x) =
        (α.app Z).map u ≫ (α.naturality g).hom.app y ≫ G.map ((α.naturality f).hom.app x) :=
      α.composition f g x
    have cancel : G.map ((τ Y).hom.app y) ≫ G.map ((τ Y).inv.app y) = 𝟙 _ := by
      rw [← G.map_comp, (τ Y).hom_inv_id_app, G.map_id]
    change (changedNaturality α τ (f ≫ g)).hom.app x ≫ v.app ((newApp X).obj x) =
      (newApp Z).map u ≫ (changedNaturality α τ g).hom.app y ≫ G.map ((changedNaturality α τ f).hom.app x)
    simp only [changedNaturality_hom_app, Functor.map_comp, Category.assoc]
    rw [n, ← Category.assoc ((α.naturality (f ≫ g)).hom.app x), old]
    simp only [Category.assoc, reassoc_of% t]
    let tail := G.map ((α.naturality f).hom.app x) ≫ G.map ((T.map f.toLoc).toFunctor.map ((τ X).hom.app x))
    have insert : tail = G.map ((τ Y).hom.app y) ≫ G.map ((τ Y).inv.app y) ≫ tail := calc
      tail = 𝟙 _ ≫ tail := (Category.id_comp tail).symm
      _ = (G.map ((τ Y).hom.app y) ≫ G.map ((τ Y).inv.app y)) ≫ tail :=
        congrArg (fun k => k ≫ tail) cancel.symm
      _ = _ := Category.assoc _ _ _
    exact congrArg (fun k => (τ Z).inv.app ((S.map (f ≫ g).toLoc).toFunctor.obj x) ≫
      (α.app Z).map u ≫ (α.naturality g).hom.app y ≫ k) insert

/-- The identity components exhibit a coherent comparison on the identical strict fibers. -/
def componentwiseStrictComparison :
    FamilyComparison (componentwiseStrictFamily Records Φ p fixed E V ev)
      (strictConditionalFamily Records Φ p fixed E V ev) :=
  (strictTransportThroughRecords Records Φ p fixed E V ev).changeApp
    (fun _ => 𝟭 _) (strictTransportThroughRecordsComponent Records Φ p fixed E V ev)

/-- At each base arrow, directly transporting a strict change is naturally isomorphic to
collapsing the record, transporting it, and restoring the strict presentation. -/
def componentwiseStrictTransportIso {X Y : B} (f : X ⟶ Y) :
    ((componentwiseStrictFamily Records Φ p fixed E V ev).map f.toLoc).toFunctor ≅
      ((strictConditionalFamily Records Φ p fixed E V ev).map f.toLoc).toFunctor :=
  (Functor.rightUnitor _).symm ≪≫
    (componentwiseStrictComparison Records Φ p fixed E V ev).naturality f ≪≫ Functor.leftUnitor _

/-- The comparison arrow preserves the transported evaluation witness. -/
theorem componentwiseStrictTransportIso_value {X Y : B} (f : X ⟶ Y)
    (x : StrictConditionalRecordFiber Records Φ p fixed E V ev X) :
    ((((componentwiseStrictFamily Records Φ p fixed E V ev).map f.toLoc).toFunctor.obj x).snd.as) =
      ((((strictConditionalFamily Records Φ p fixed E V ev).map f.toLoc).toFunctor.obj x).snd.as) :=
  Discrete.eq_of_hom (((componentwiseStrictTransportIso Records Φ p fixed E V ev f).hom.app x).snd)

end Transport

namespace Examples

/-- Select one of the two displays as an object of the induced category. -/
def displayName (b : Bool) : IdentifiedRuleNames := b

/-- The unique arrow between the two distinct displays in the indiscrete two-object groupoid. -/
private def displayIso : displayName false ≅ displayName true :=
  InducedCategory.isoMk (F := fun _ : Bool => Discrete.mk PUnit.unit)
    (X := displayName false) (Y := displayName true) (Iso.refl _)

/-- The only original record displays the identity of the first object. -/
def displayRecord : Discrete PUnit.{1} ⥤ ChangeGroupoid IdentifiedRuleNames :=
  (Functor.const _).obj (change IdentifiedRuleNames (𝟙 (displayName false)))

/-- The same record can be displayed as a change with a distinct codomain. -/
def strictDisplay :
    StrictEndpointFiber (CategoricalPullback.π₂ displayRecord (𝟭 _) ⋙
      EndpointChoice.source.functor IdentifiedRuleNames) ⟨displayName false⟩ :=
  let c : IsoExpanded displayRecord :=
    ⟨⟨PUnit.unit⟩, change IdentifiedRuleNames displayIso.hom,
      Core.isoMk (Arrow.isoMk (Iso.refl _) displayIso (by simp [displayRecord, change]))⟩
  ⟨endpointFiberObj _ _ c (Iso.refl _), ⟨rfl, rfl⟩⟩

/-- Identity transport of the displayed change keeps its second object. Collapse and restoration
choose the first object as codomain. The unit compares these distinct displays in the strict fiber. -/
theorem componentwise_display_codomain_differs :
    let x := strictDisplay
    let H := strictEndpointPresentation displayRecord .source ⟨displayName false⟩
    let restored := H.inverse.obj (H.functor.obj x)
    ((mapChanges (𝟭 IdentifiedRuleNames)).obj x.obj.fst.snd).of.right ≠
      restored.obj.fst.snd.of.right ∧ Nonempty (x ≅ restored) :=
  ⟨(fun h => Bool.false_ne_true h.symm),
    ⟨(strictEndpointPresentation displayRecord .source ⟨displayName false⟩).unitIso.app _⟩⟩

end Examples

end SHIGURE.ConstrainedChanges
