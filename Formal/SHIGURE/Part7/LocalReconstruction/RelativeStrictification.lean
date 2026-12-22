import Formal.SHIGURE.Part7.LocalReconstruction.RelativeChanges
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeEvaluations

/-! # Keeping witnesses while replacing an actual endpoint (Theorem 22.5)

Apply the record and change readings to every entry of the expansion
of Construction 8.8. An identification on the new arrow induces the
original mark on the retained record. The collapse square controls the
evaluation and the replacement square controls every comparison.

## Implementation notes

The expanded groupoid of Construction 8.8 stores the original record as well as an
isomorphic representative of its change. An unrestricted replacement of the record
itself would require an extra lifting condition on the parameter and witness data.
-/

noncomputable section

universe u v w z r s t h k

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor ConstrainedChanges SemanticChanges

namespace Expanded

variable {X : Type u} [Groupoid.{v} X] {Y : Type w} [Groupoid.{z} Y]
  {C : Type r} [Category.{s} C] {D : Type t} [Category.{h} D]
  {Φ : X ⥤ ChangeGroupoid C} {Ψ : Y ⥤ ChangeGroupoid D}
  (H : X ⥤ Y) (F : C ⥤ D) (e : H ⋙ Ψ ≅ Φ ⋙ mapChanges F)

/-- Read the record, the added semantic change and their specified isomorphism. -/
def reading : IsoExpanded Φ ⥤ IsoExpanded Ψ :=
  pullbackMap H (mapChanges F) (mapChanges F) e (Iso.refl _)

/-- The equation for the added comparison is both preserved and reflected. -/
theorem comparison_iff [(mapChanges F).Faithful] (x y : IsoExpanded Φ)
    (γ : x.fst ⟶ y.fst) (δ : x.snd ⟶ y.snd) :
    Ψ.map (H.map γ) ≫ ((reading H F e).obj y).iso.hom =
      ((reading H F e).obj x).iso.hom ≫ (mapChanges F).map δ ↔
      Φ.map γ ≫ y.iso.hom = x.iso.hom ≫ δ :=
  Pullback.square_iff (F := Φ) (F' := Ψ)
    (G := 𝟭 (ChangeGroupoid C)) (G' := 𝟭 (ChangeGroupoid D))
    H (mapChanges F) (mapChanges F) e (Iso.refl _) x y γ δ

/-- The chosen comparison of records and changes is the first factor in the transported
gluing isomorphism. -/
theorem glue (x : IsoExpanded Φ) :
    ((reading H F e).obj x).iso = e.app x.fst ≪≫ (mapChanges F).mapIso x.iso := by
  apply Iso.ext
  change e.hom.app x.fst ≫ (mapChanges F).map x.iso.hom ≫ 𝟙 _ = _
  rw [Category.comp_id]
  rfl

variable (p : EndpointChoice) (a : ModelGroupoid C)

/-- The endpoint now projects from the added actual arrow. -/
def expandedCell :
    reading H F e ⋙ (CategoricalPullback.π₂ Ψ (𝟭 _) ⋙ p.functor D) ≅
      (CategoricalPullback.π₂ Φ (𝟭 _) ⋙ p.functor C) ⋙ F.core := by
  cases p <;> exact Iso.refl _

/-- Reading the original record includes the comparison of the two forgetful functors. -/
def recordCell :
    H ⋙ (Ψ ⋙ p.functor D) ≅ (Φ ⋙ p.functor C) ⋙ F.core := by
  cases p
  · exact isoWhiskerRight e (source D)
  · exact isoWhiskerRight e (target D)

/-- Read the expanded endpoint after retaining the specified replacement and its mark. -/
def fixed : ExpandedEndpointFiber Φ p a ⥤ ExpandedEndpointFiber Ψ p (F.core.obj a) :=
  endpointFiberMap (reading H F e) F.core (expandedCell H F e p) a _ (Iso.refl _)

/-- Read the original endpoint fiber to compare with collapse of the expansion. -/
def original : RecordEndpointFiber Φ p a ⥤ RecordEndpointFiber Ψ p (F.core.obj a) :=
  endpointFiberMap H F.core (recordCell H F e p) a _ (Iso.refl _)

/-- The endpoint of the transported gluing and the transported mark compose to
the image of the original identification, including the record comparison. -/
theorem collapse_mark (x : ExpandedEndpointFiber Φ p a) :
    ((collapseExpandedFiber Ψ p (F.core.obj a)).obj ((fixed H F e p a).obj x)).iso =
      ((original H F e p a).obj ((collapseExpandedFiber Φ p a).obj x)).iso := by
  apply Iso.ext
  change (p.functor D).map ((reading H F e).obj x.fst).iso.hom ≫
      (expandedCell H F e p).hom.app x.fst ≫ F.core.map x.iso.hom ≫ 𝟙 _ =
    (recordCell H F e p).hom.app x.fst.fst ≫
      F.core.map ((p.functor C).map x.fst.iso.hom ≫ x.iso.hom) ≫ 𝟙 _
  rw [glue,Iso.trans_hom,CategoryTheory.Functor.map_comp,F.core.map_comp,
    Category.comp_id,Category.comp_id,Category.assoc]
  cases p <;> simp [expandedCell,recordCell] <;> rfl

/-- Both ways through the collapse square use the same mark, namely
the image of the endpoint of the gluing followed by the given mark. -/
def collapse : fixed H F e p a ⋙ collapseExpandedFiber Ψ p (F.core.obj a) ≅
    collapseExpandedFiber Φ p a ⋙ original H F e p a :=
  NatIso.ofComponents (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
    simp only [Iso.refl_hom,CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id]
    exact congrArg Iso.hom (collapse_mark H F e p a x).symm)) (by
      intro x y f
      apply CategoricalPullback.hom_ext
      · change H.map f.fst.fst ≫ 𝟙 _ = 𝟙 _ ≫ H.map f.fst.fst
        rw [Category.id_comp,Category.comp_id]
      · exact Subsingleton.elim _ _)

/-- The explicit collapse square gives the same evaluation, including
dependence on the identification. -/
theorem value {E : Type k} (v : RecordEndpointFiber Φ p a ⥤ Discrete E)
    (P : RecordEndpointFiber Ψ p (F.core.obj a) ⥤ RecordEndpointFiber Φ p a)
    (u : original H F e p a ⋙ P ≅ 𝟭 _) (V : Set E) (x : ExpandedEndpointFiber Φ p a) :
    ((expandedEvaluation Ψ p (F.core.obj a) (EvaluationTables.read P v V).evaluation).obj
      ((fixed H F e p a).obj x)).as = ((expandedEvaluation Φ p a v).obj x).as := by
  let t := (EvaluationTables.read P v V).evaluation
  exact (Discrete.eq_of_hom (t.map ((collapse H F e p a).hom.app x))).trans
    (EvaluationTables.value_read _ P u v V _)

/-- The strict object keeps the actual record and every one of its witnesses. -/
theorem record (x : ExpandedEndpointFiber Φ p a) :
    (strictifyExpandedObj Ψ p (F.core.obj a) ((fixed H F e p a).obj x)).obj.fst.fst =
      H.obj (strictifyExpandedObj Φ p a x).obj.fst.fst := rfl

/-- The displayed replacement itself is sent to the displayed replacement. -/
theorem change (x : ExpandedEndpointFiber Φ p a) :
    (strictifyExpandedObj Ψ p (F.core.obj a) ((fixed H F e p a).obj x)).obj.fst.snd =
      (mapChanges F).obj (strictifyExpandedObj Φ p a x).obj.fst.snd := by
  cases p <;> exact Changes.strictify F _ a (expandedActualFiber Φ _ a x)

/-- The strict representative viewed in the expanded groupoid. -/
def replace {A : Type r} [Category.{s} A]
    (P : X ⥤ ChangeGroupoid A) (q : EndpointChoice) (b : ModelGroupoid A) :
    ExpandedEndpointFiber P q b ⥤ ExpandedEndpointFiber P q b :=
  strictifyExpandedFunctor P q b ⋙
    (StrictEndpointProperty (CategoricalPullback.π₂ P (𝟭 _) ⋙ q.functor A) b).ι

/-- The comparison in Corollary 8.9, including naturality on all the arrows. -/
def replacement (P : X ⥤ ChangeGroupoid C) (q : EndpointChoice) (b : ModelGroupoid C) :
    𝟭 _ ≅ replace P q b :=
  NatIso.ofComponents (strictifyExpandedIso P q b) (by
    intro x y f
    change f ≫ _ = (strictifyExpandedIso P q b x).hom ≫
      (strictifyExpandedIso P q b x).inv ≫ f ≫ _
    rw [Iso.hom_inv_id_assoc])

/-- Commutation with the strictification functor on comparisons, keeping the
identifications that relate each actual arrow to its replacement. -/
def strictification :
    replace Φ p a ⋙ fixed H F e p a ≅ fixed H F e p a ⋙ replace Ψ p (F.core.obj a) :=
  isoWhiskerRight (replacement Φ p a).symm (fixed H F e p a) ≪≫
    isoWhiskerLeft (fixed H F e p a) (replacement Ψ p (F.core.obj a))

/-- The comparison of the two strict replacements is the identity on the
record, hence on every one of its retained witnesses. -/
theorem strictification_record (x : ExpandedEndpointFiber Φ p a) :
    ((strictification H F e p a).hom.app x).fst.fst = 𝟙 (H.obj x.fst.fst) := by
  change H.map (𝟙 x.fst.fst) ≫ 𝟙 _ = 𝟙 _
  rw [H.map_id,Category.id_comp]

/-- Reconstruction of all expanded records with their specified fixed mark. -/
theorem isEquivalence (N : C ≌ D) [H.IsEquivalence]
    (e' : H ⋙ Ψ ≅ Φ ⋙ mapChanges N.functor) :
    (fixed H N.functor e' p a).IsEquivalence := by
  letI : (mapChanges N.functor).IsEquivalence := (Changes.all N).isEquivalence_functor
  letI : N.functor.core.IsEquivalence := N.core.isEquivalence_functor
  letI : (reading H N.functor e').IsEquivalence :=
    Pullback.isEquivalence (F := Φ) (F' := Ψ)
      (G := 𝟭 (ChangeGroupoid C)) (G' := 𝟭 (ChangeGroupoid D))
      H (mapChanges N.functor) (mapChanges N.functor) e' (Iso.refl _)
  exact Endpoint.isEquivalence _ _ (expandedCell H N.functor e' p) a _ _

end Expanded

end SHIGURE.Reconstruction.Relative
