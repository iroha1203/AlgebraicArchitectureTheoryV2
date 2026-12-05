import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionTransport

/-! # Presentation equivalences of all fixed-diagram completions

The inverse uses the inverse meaning functor and the inverse unit on the
fixed diagram. The unit and counit retain every component of the originally
specified fixed identification, as well as every comparison morphism.

## Implementation notes

We transport the existing fixed-identification fiber along the given
equivalence. Using only an equivalence on object classes would discard the
fixed-identification equation on every comparison morphism.
-/

universe u v u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
variable {J : Type u} [Category.{v} J] {K : Type u₁} [Category.{v₁} K]
  {A : Type u₂} [Category.{v₂} A] {B : Type u₃} [Category.{v₃} B]

/-- Generic cancellation API used in the unit/counit compatibility of presentation transport. -/
private theorem iso_pair_with_units {C : Type*} [Category* C] {a b c : C}
    (e : a ≅ b) (f : a ⟶ c) :
    e.hom ≫ (𝟙 b ≫ (𝟙 b ≫ (e.inv ≫ f))) = f := by
  simpa only [CategoryTheory.Category.id_comp] using e.hom_inv_id_assoc f

/-- Transport of the fixed diagram changes the specified identification,
while retaining the entire underlying diagram and all comparisons. -/
def diagramCompletionChangeFixed (ι : K ⥤ J) {d d' : K ⥤ A} (δ : d ≅ d') :
    DiagramCompletion ι d ⥤ DiagramCompletion ι d' where
  obj x := ⟨x.fst, x.snd, x.iso ≪≫ Core.isoMk δ⟩
  map f := ⟨f.fst, f.snd, by simp⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Restriction reads a comparison at the corresponding fixed vertex. -/
@[simp] theorem diagramRestriction_map_component (ι : K ⥤ J)
    {D D' : Core (J ⥤ A)} (β : D ⟶ D') (k : K) :
    ((diagramRestriction ι).map β).iso.hom.app k =
      β.iso.hom.app (ι.obj k) := rfl

/-- Changing the fixed identification retains the entire comparison. -/
@[simp] theorem diagramCompletionChangeFixed_map_fst (ι : K ⥤ J)
    {d d' : K ⥤ A} (δ : d ≅ d') {x y : DiagramCompletion ι d} (f : x ⟶ y) :
    ((diagramCompletionChangeFixed ι δ).map f).fst = f.fst := rfl

/-- Postcomposition retains the given fixed identification componentwise. -/
theorem diagramCompletionPostcompose_fixed (ι : K ⥤ J) (d : K ⥤ A)
    (F : A ⥤ B) (x : DiagramCompletion ι d) (k : K) :
    (fixedIdentification ι (d ⋙ F)
      ((diagramCompletionPostcompose ι d F).obj x)).hom.app k =
      F.map ((fixedIdentification ι d x).hom.app k) := by
  simp [fixedIdentification, diagramCompletionPostcompose, endpointFiberMap,
    diagramPostcomposeRestrictionIso]

/-- Postcomposition transports every comparison, rather than just objects. -/
theorem diagramCompletionPostcompose_map (ι : K ⥤ J) (d : K ⥤ A)
    (F : A ⥤ B) {x y : DiagramCompletion ι d} (f : x ⟶ y) :
    ((diagramCompletionPostcompose ι d F).map f).fst.iso =
      isoWhiskerRight f.fst.iso F := rfl

/-- Inverse presentation transport: apply the inverse meaning functor,
then identify the transported fixed diagram using the inverse unit. -/
def diagramCompletionPresentationInverse (ι : K ⥤ J) (d : K ⥤ A) (E : A ≌ B) :
    DiagramCompletion ι (d ⋙ E.functor) ⥤ DiagramCompletion ι d :=
  diagramCompletionPostcompose ι (d ⋙ E.functor) E.inverse ⋙
    diagramCompletionChangeFixed ι ((E.congrRight (E := K)).unitIso.app d).symm

/-- The original identification is preserved by the equivalence unit. -/
def diagramCompletionPresentationUnit (ι : K ⥤ J) (d : K ⥤ A) (E : A ≌ B) :
    𝟭 (DiagramCompletion ι d) ≅
      diagramCompletionPostcompose ι d E.functor ⋙
        diagramCompletionPresentationInverse ι d E :=
  NatIso.ofComponents (fun x =>
    CategoricalPullback.mkIso
      (Core.isoMk ((E.congrRight (E := J)).unitIso.app x.fst.of))
      (Iso.refl _) (by
        apply Core.hom_ext
        ext k
        simp [diagramCompletionPresentationInverse, diagramCompletionPostcompose,
          endpointFiberMap, diagramPostcomposeRestrictionIso,
          diagramCompletionChangeFixed, Category.assoc]
        change E.unitIso.hom.app (x.fst.of.obj (ι.obj k)) ≫
          (𝟙 _ ≫ (E.inverse.map (𝟙 _) ≫
            (E.unitIso.inv.app (x.fst.of.obj (ι.obj k)) ≫ x.iso.hom.iso.hom.app k))) =
              x.iso.hom.iso.hom.app k
        rw [CategoryTheory.Functor.map_id]
        exact iso_pair_with_units (E.unitIso.app (x.fst.of.obj (ι.obj k)))
          (x.iso.hom.iso.hom.app k))) (by
          intro x y f
          apply CategoricalPullback.hom_ext
          · apply Core.hom_ext
            ext j
            simp [diagramCompletionPresentationInverse, diagramCompletionPostcompose,
              endpointFiberMap, diagramCompletionChangeFixed]
          · apply Subsingleton.elim)

/-- The inverse transport followed by evaluation is compared by the actual
counit on every vertex; its fixed component satisfies Equation (8.2). -/
def diagramCompletionPresentationCounit (ι : K ⥤ J) (d : K ⥤ A) (E : A ≌ B) :
    diagramCompletionPresentationInverse ι d E ⋙
      diagramCompletionPostcompose ι d E.functor ≅
        𝟭 (DiagramCompletion ι (d ⋙ E.functor)) :=
  NatIso.ofComponents (fun x =>
    CategoricalPullback.mkIso
      (Core.isoMk ((E.congrRight (E := J)).counitIso.app x.fst.of))
      (Iso.refl _) (by
        apply Core.hom_ext
        ext k
        simp [diagramCompletionPresentationInverse, diagramCompletionPostcompose,
          endpointFiberMap, diagramPostcomposeRestrictionIso,
          diagramCompletionChangeFixed, Category.assoc]
        change E.counitIso.hom.app (x.fst.of.obj (ι.obj k)) ≫ x.iso.hom.iso.hom.app k =
          𝟙 _ ≫ (E.functor.map (𝟙 _) ≫
            (E.counitIso.hom.app (x.fst.of.obj (ι.obj k)) ≫ x.iso.hom.iso.hom.app k))
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp,
          CategoryTheory.Category.id_comp])) (by
          intro x y f
          apply CategoricalPullback.hom_ext
          · apply Core.hom_ext
            ext j
            simp [diagramCompletionPresentationInverse, diagramCompletionPostcompose,
              endpointFiberMap, diagramCompletionChangeFixed]
          · apply Subsingleton.elim)

/-- Theorem 8.12(5): every meaning-category equivalence induces an
 equivalence on all completions, with no recovery premise or certificate. -/
def diagramCompletionPresentationEquivalence (ι : K ⥤ J) (d : K ⥤ A)
    (E : A ≌ B) : DiagramCompletion ι d ≌ DiagramCompletion ι (d ⋙ E.functor) :=
  CategoryTheory.Equivalence.mk (diagramCompletionPostcompose ι d E.functor)
    (diagramCompletionPresentationInverse ι d E)
    (diagramCompletionPresentationUnit ι d E)
    (diagramCompletionPresentationCounit ι d E)

/-- Identity meaning transport agrees with the identity completion functor,
after the canonical fixed-diagram unitor. -/
def diagramCompletionPostcomposeId (ι : K ⥤ J) (d : K ⥤ A) :
    diagramCompletionPostcompose ι d (𝟭 A) ⋙
      diagramCompletionChangeFixed ι (Functor.rightUnitor d) ≅
        𝟭 (DiagramCompletion ι d) :=
  NatIso.ofComponents (fun x => CategoricalPullback.mkIso
    (Core.isoMk (Functor.rightUnitor x.fst.of)) (Iso.refl _) (by
      apply Core.hom_ext
      ext k
      simp [diagramCompletionPostcompose, endpointFiberMap,
        diagramPostcomposeRestrictionIso, diagramCompletionChangeFixed])) (by
          intro x y f
          apply CategoricalPullback.hom_ext
          · apply Core.hom_ext
            ext j
            simp [diagramCompletionPostcompose, endpointFiberMap]
            change f.fst.iso.hom.app j ≫ 𝟙 _ = 𝟙 _ ≫ f.fst.iso.hom.app j
            rw [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]
          · apply Subsingleton.elim)

variable {C : Type u₄} [Category.{v₄} C]

/-- Composing meaning functors or composing their completion transports
gives naturally isomorphic functors, with the actual fixed associator. -/
def diagramCompletionPostcomposeComp (ι : K ⥤ J) (d : K ⥤ A)
    (F : A ⥤ B) (G : B ⥤ C) :
    (diagramCompletionPostcompose ι d F ⋙
      diagramCompletionPostcompose ι (d ⋙ F) G) ⋙
        diagramCompletionChangeFixed ι (Functor.associator d F G) ≅
          diagramCompletionPostcompose ι d (F ⋙ G) :=
  NatIso.ofComponents (fun x => CategoricalPullback.mkIso
    (Core.isoMk (Functor.associator x.fst.of F G)) (Iso.refl _) (by
      apply Core.hom_ext
      ext k
      simp [diagramCompletionPostcompose, endpointFiberMap,
        diagramPostcomposeRestrictionIso, diagramCompletionChangeFixed,
        Category.assoc]
      change (𝟙 _ ≫ (𝟙 _ ≫ G.map (F.map (x.iso.hom.iso.hom.app k)))) =
        𝟙 _ ≫ (G.map (𝟙 _) ≫ G.map (F.map (x.iso.hom.iso.hom.app k)))
      rw [CategoryTheory.Functor.map_id])) (by
          intro x y f
          apply CategoricalPullback.hom_ext
          · apply Core.hom_ext
            ext j
            simp [diagramCompletionPostcompose, endpointFiberMap]
          · apply Subsingleton.elim)

/-- A natural isomorphism of meaning functors acts on all completions,
including the transported fixed diagram and its specified identification. -/
def diagramCompletionPostcomposeIso (ι : K ⥤ J) (d : K ⥤ A)
    {F G : A ⥤ B} (η : F ≅ G) :
    diagramCompletionPostcompose ι d F ⋙
      diagramCompletionChangeFixed ι (isoWhiskerLeft d η) ≅
        diagramCompletionPostcompose ι d G :=
  NatIso.ofComponents (fun x => CategoricalPullback.mkIso
    (Core.isoMk (isoWhiskerLeft x.fst.of η)) (Iso.refl _) (by
      apply Core.hom_ext
      ext k
      simp [diagramCompletionPostcompose, endpointFiberMap,
        diagramPostcomposeRestrictionIso, diagramCompletionChangeFixed]
      change η.hom.app (x.fst.of.obj (ι.obj k)) ≫
        (𝟙 _ ≫ G.map (x.iso.hom.iso.hom.app k)) =
          𝟙 _ ≫ (η.hom.app (x.fst.of.obj (ι.obj k)) ≫
            G.map (x.iso.hom.iso.hom.app k))
      rw [CategoryTheory.Category.id_comp, CategoryTheory.Category.id_comp])) (by
            intro x y f
            apply CategoricalPullback.hom_ext
            · apply Core.hom_ext
              ext j
              simp [diagramCompletionPostcompose, endpointFiberMap]
            · apply Subsingleton.elim)

end SHIGURE.ConstrainedChanges
