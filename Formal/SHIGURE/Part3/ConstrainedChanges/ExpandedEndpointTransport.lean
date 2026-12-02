import Formal.SHIGURE.Part3.ConstrainedChanges.StrictConditionalFamily

/-! # Componentwise transport in the isomorphism-expanded endpoint presentation

Construction 8.8 transports both the original record and its displayed change.
The forgetful comparison identifies their transported endpoints before evaluation.
-/

universe b h u v i j

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits SHIGURE.SemanticChanges

variable {B : Type b} [Category.{h} B]

/-- The identity comparison retains the original family unit and compositor. -/
def FamilyComparison.identity (K : Pseudofunctor (LocallyDiscrete B) Cat.{v,u}) :
    FamilyComparison K K where
  app _ := 𝟭 _
  naturality _ := Iso.refl _
  unit := by intros; simp
  composition := by intros; simp

variable {F : Pseudofunctor (LocallyDiscrete B) Cat.{v,u}}
  (Records : Pseudofunctor (LocallyDiscrete B) Cat.{j,i})
  (Φ : FamilyComparison Records (changeFamily F))

/-- The expanded family transports the actual change as the second pullback component. -/
abbrev expandedRecordFamily :=
  twoPullbackFamily Records (changeFamily F) (changeFamily F) Φ
    (FamilyComparison.identity (changeFamily F))

/-- The second leg reads the independently displayed change in every fiber. -/
abbrev expandedActualChange :=
  twoPullbackSecondProjection Records (changeFamily F) (changeFamily F) Φ
    (FamilyComparison.identity (changeFamily F))

/-- The transported record and displayed change are the images under their original functors. -/
theorem expandedRecordTransport_components {X Y : B} (f : X ⟶ Y)
    (x : (expandedRecordFamily Records Φ).obj ⟨X⟩) :
    let y := ((expandedRecordFamily Records Φ).map f.toLoc).toFunctor.obj x
    y.fst = (Records.map f.toLoc).toFunctor.obj x.fst ∧
      y.snd = ((changeFamily F).map f.toLoc).toFunctor.obj x.snd := ⟨rfl, rfl⟩

/-- The transported gluing inserts the original forgetful comparison. -/
theorem expandedRecordTransport_gluing {X Y : B} (f : X ⟶ Y)
    (x : (expandedRecordFamily Records Φ).obj ⟨X⟩) :
    (((expandedRecordFamily Records Φ).map f.toLoc).toFunctor.obj x).iso =
      (Φ.naturality f).app x.fst ≪≫ ((changeFamily F).map f.toLoc).toFunctor.mapIso x.iso := by
  apply Iso.ext
  change _ ≫ _ ≫ 𝟙 _ = _
  simp

/-- Every comparison transports independently in the record and change fibers. -/
theorem expandedRecordTransport_map {X Y : B} (f : X ⟶ Y)
    {x y : (expandedRecordFamily Records Φ).obj ⟨X⟩} (k : x ⟶ y) :
    let m := ((expandedRecordFamily Records Φ).map f.toLoc).toFunctor.map k
    m.fst = (Records.map f.toLoc).toFunctor.map k.fst ∧
      m.snd = ((changeFamily F).map f.toLoc).toFunctor.map k.snd := ⟨rfl, rfl⟩

variable [∀ a : B, IsGroupoid (Records.obj ⟨a⟩)] (p : EndpointChoice)
  (fixed : FamilyComparison (terminalGroupoidFamily (B := B)) (modelComparisonFamily F))

attribute [local instance] recordFiberGroupoid

/-- Fix the selected end of the actual displayed change after componentwise transport. -/
abbrev expandedEndpointFamily :=
  endpointChangeFamily (expandedRecordFamily Records Φ) (modelComparisonFamily F)
    ((expandedActualChange Records Φ).comp (p.family F)) (fixedModelPoint fixed)

omit [∀ a : B, IsGroupoid (Records.obj ⟨a⟩)] in
/-- The outer identification follows the actual change and the transported fixed point. -/
theorem expandedEndpointTransport_gluing {X Y : B} (f : X ⟶ Y)
    (x : (expandedEndpointFamily Records Φ p fixed).obj ⟨X⟩) :
    (((expandedEndpointFamily Records Φ p fixed).map f.toLoc).toFunctor.obj x).iso =
      ((p.family F).naturality f).app x.fst.snd ≪≫
        ((modelComparisonFamily F).map f.toLoc).toFunctor.mapIso x.iso ≪≫
          ((fixedModelPoint fixed).naturality f).symm.app x.snd := by
  apply Iso.ext
  change (((p.family F).app Y).map (𝟙 _) ≫ ((p.family F).naturality f).hom.app x.fst.snd) ≫
      _ ≫ _ = _
  rw [((p.family F).app Y).map_id, Category.id_comp]
  change ((p.family F).naturality f).hom.app x.fst.snd ≫
      ((modelComparisonFamily F).map f.toLoc).toFunctor.map x.iso.hom ≫
        ((fixedModelPoint fixed).naturality f).inv.app x.snd = _
  rfl

/-- Composing a commuting square on the left and right preserves its equality. -/
private theorem composeSquare {M : Type*} [Category* M] {a b c d e t : M}
    (l : a ⟶ b) {m : b ⟶ c} {n : c ⟶ e} {m' : b ⟶ d} {n' : d ⟶ e}
    (r : e ⟶ t) (w : m ≫ n = m' ≫ n') :
    l ≫ m ≫ n ≫ r = l ≫ m' ≫ n' ≫ r := by
  simpa only [Category.assoc] using congrArg (fun k => l ≫ k ≫ r) w

/-- Naturality of the endpoint comparison moves the transported gluing across the endpoint map. -/
private theorem collapseGluing {X Y : B} (f : X ⟶ Y)
    (x : (expandedEndpointFamily Records Φ p fixed).obj ⟨X⟩) :
    let y := ((expandedEndpointFamily Records Φ p fixed).map f.toLoc).toFunctor.obj x
    let z := (collapseExpandedFiber (Φ.app X) p ((fixed.app X).obj ⟨PUnit.unit⟩)).obj x
    let R := endpointChangeFamily Records (modelComparisonFamily F)
      (Φ.comp (p.family F)) (fixedModelPoint fixed)
    ((p.functor (F.obj ⟨Y⟩)).mapIso y.fst.iso ≪≫ y.iso).hom =
      ((R.map f.toLoc).toFunctor.obj z).iso.hom := by
  let P := p.family F
  have n := (P.naturality f).hom.naturality x.fst.iso.hom
  dsimp only [Functor.comp_map] at n
  dsimp only
  have inner : (((expandedEndpointFamily Records Φ p fixed).map f.toLoc).toFunctor.obj x).fst.iso =
      (Φ.naturality f).app x.fst.fst ≪≫
        ((changeFamily F).map f.toLoc).toFunctor.mapIso x.fst.iso :=
    expandedRecordTransport_gluing Records Φ f x.fst
  rw [expandedEndpointTransport_gluing, inner]
  change (P.app Y).map ((Φ.naturality f).hom.app x.fst.fst ≫ _) ≫
      (P.naturality f).hom.app x.fst.snd ≫ _ ≫ _ =
    ((P.app Y).map ((Φ.naturality f).hom.app x.fst.fst) ≫ _) ≫
      ((modelComparisonFamily F).map f.toLoc).toFunctor.map
        ((P.app X).map x.fst.iso.hom ≫ x.iso.hom) ≫ _
  simp only [Functor.map_comp, Category.assoc]
  exact composeSquare ((P.app Y).map ((Φ.naturality f).hom.app x.fst.fst))
    (((modelComparisonFamily F).map f.toLoc).toFunctor.map x.iso.hom ≫
      ((fixedModelPoint fixed).naturality f).inv.app x.snd) n

/-- An identity comparison between two pullback objects with the same coordinates
satisfies the gluing square whenever their gluing maps agree. -/
private theorem identityGluingSquare {A D M : Type*} [Category* A] [Category* D] [Category* M]
    (L : A ⥤ M) (R : D ⥤ M) {a : A} {b : D} {g k : L.obj a ⟶ R.obj b} (w : g = k) :
    L.map (𝟙 a) ≫ g = k ≫ R.map (𝟙 b) := by
  simp [w]

/-- The point-legged component of an endpoint fiber comparison is unique. -/
private theorem pointHomExt {x y : Discrete PUnit.{1}} (f g : x ⟶ y) : f = g :=
  Subsingleton.elim _ _

/-- Collapse commutes coherently with the original change transport. Its naturality
component has identity original record and identity fixed-point component. -/
def collapseExpandedEndpointComparison :
    FamilyComparison (expandedEndpointFamily Records Φ p fixed)
      (endpointChangeFamily Records (modelComparisonFamily F)
        (Φ.comp (p.family F)) (fixedModelPoint fixed)) where
  app X := collapseExpandedFiber (Φ.app X) p ((fixed.app X).obj ⟨PUnit.unit⟩)
  naturality {X Y} f := NatIso.ofComponents (fun x =>
    CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _)
      (identityGluingSquare ((Φ.comp (p.family F)).app Y) ((fixedModelPoint fixed).app Y)
        (collapseGluing Records Φ p fixed f x).symm)) (by
      intro x y k
      apply CategoricalPullback.hom_ext
      · change (Records.map f.toLoc).toFunctor.map k.fst.fst ≫ 𝟙 _ =
          𝟙 _ ≫ (Records.map f.toLoc).toFunctor.map k.fst.fst
        simp
      · exact pointHomExt _ _)
  unit := by
    intro X x
    apply CategoricalPullback.hom_ext
    · change 𝟙 _ ≫ (Records.mapId ⟨X⟩).hom.toNatTrans.app x.fst.fst =
        (Records.mapId ⟨X⟩).hom.toNatTrans.app x.fst.fst
      exact Category.id_comp _
    · exact pointHomExt _ _
  composition := by
    intro X Y Z f g x
    apply CategoricalPullback.hom_ext
    · change 𝟙 _ ≫ (Records.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x.fst.fst =
        (Records.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x.fst.fst ≫ 𝟙 _ ≫
          (Records.map g.toLoc).toFunctor.map (𝟙 _)
      simp
    · exact pointHomExt _ _

end SHIGURE.ConstrainedChanges
