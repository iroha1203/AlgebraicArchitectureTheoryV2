import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramStrictification
import Formal.SHIGURE.Part3.ConstrainedChanges.StrictConditionalFamily

/-! # Strictification of a record with its original fixed identification

The original admitted record is the first coordinate of a categorical pullback.
The second coordinate is a strict completion, identified with the completion
carried by that same record. Evaluation reads the first coordinate so that it
can use the original identification and any witness retained by the record.
-/

universe u v w c hc hj hk ha e

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits

/-- The first projection of a pullback along an equivalence is an equivalence. -/
private theorem pullbackProjection_isEquivalence
    {C : Type*} {D : Type*} {M : Type*}
    [Category* C] [Category* D] [Category* M]
    (F : C ⥤ M) (G : D ⥤ M) [G.IsEquivalence] :
    (CategoricalPullback.π₁ F G).IsEquivalence := by
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro x y a b h
    have left : a.fst = b.fst := h
    apply CategoricalPullback.hom_ext left
    apply G.map_injective
    apply (cancel_epi x.iso.hom).mp
    rw [← a.w, ← b.w, left]
  · intro x y f
    let g := G.preimage (x.iso.inv ≫ F.map f ≫ y.iso.hom)
    refine ⟨⟨f, g, ?_⟩, rfl⟩
    change F.map f ≫ y.iso.hom = x.iso.hom ≫ G.map g
    rw [show G.map g = _ from G.map_preimage _, Iso.hom_inv_id_assoc]
  · intro x
    exact ⟨⟨x, G.objPreimage (F.obj x), (G.objObjPreimageIso (F.obj x)).symm⟩,
      ⟨Iso.refl _⟩⟩

/-- Choose the pullback lift with the original record as its first coordinate. -/
private def liftAlongEquivalence {C D M : Type*} [Category* C] [Category* D] [Category* M]
    (F : C ⥤ M) (e : D ≌ M) : C ⥤ CategoricalPullback F e.functor where
  obj x := ⟨x, e.inverse.obj (F.obj x), (e.counitIso.app (F.obj x)).symm⟩
  map f := ⟨f, e.inverse.map (F.map f), e.counitIso.inv.naturality (F.map f)⟩
  map_id x := CategoricalPullback.hom_ext rfl (by simp)
  map_comp f g := CategoricalPullback.hom_ext rfl (by simp)

/-- Package the projection with a lift that preserves the record definitionally. -/
private def pullbackProjectionEquivalence {C D M : Type*} [Category* C] [Category* D] [Category* M]
    (F : C ⥤ M) (e : D ≌ M) : CategoricalPullback F e.functor ≌ C := by
  let π := CategoricalPullback.π₁ F e.functor
  let lift := liftAlongEquivalence F e
  letI := pullbackProjection_isEquivalence F e.functor
  let faithful := Functor.FullyFaithful.ofFullyFaithful π
  let component (x : CategoricalPullback F e.functor) : x ≅ lift.obj x.fst :=
    faithful.preimageIso (X := x) (Y := lift.obj x.fst) (Iso.refl _)
  have read (x : CategoricalPullback F e.functor) : π.map (component x).hom = 𝟙 x.fst := by
    simp only [component, Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage,
      Iso.refl_hom]
    rfl
  refine {
    functor := π
    inverse := lift
    unitIso := NatIso.ofComponents component ?_
    counitIso := Iso.refl _
    functor_unitIso_comp := ?_ }
  · intro x y f
    apply π.map_injective
    rw [π.map_comp, π.map_comp]
    change π.map f ≫ π.map (component y).hom =
      π.map (component x).hom ≫ π.map (lift.map (π.map f))
    rw [read, read]
    exact (Category.comp_id (π.map f)).trans (Category.id_comp (π.map f)).symm
  · intro x
    change π.map (component x).hom ≫ 𝟙 x.fst = 𝟙 x.fst
    rw [read]
    exact Category.id_comp _

variable {J : Type u} {K : Type v} {A : Type w} {C : Type c}
  [Category.{hj} J] [Category.{hk} K] [Category.{ha} A] [Groupoid.{hc} C]
  (ι : K ⥤ J) (fixed : K ⥤ A) (records : C ⥤ DiagramCompletion ι fixed)

/-- A display retains the admitted record and identifies its original
completion, including its fixed identification, with a strict completion. -/
abbrev GivenCompletionStrictDisplay :=
  CategoricalPullback records (IsStrictDiagramCompletion ι fixed).ι

/-- The strict completions inherit the original completion groupoid. -/
local instance givenStrictCompletionGroupoid : Groupoid (StrictDiagramCompletion ι fixed) :=
  fullSubcategoryGroupoid (IsStrictDiagramCompletion ι fixed)

/-- Display instance for Theorem 8.12. Invertibility of admitted record comparisons and strict
completion comparisons gives inverses over the same completion. -/
local instance givenCompletionDisplayGroupoid : Groupoid (GivenCompletionStrictDisplay ι fixed records) :=
  categoricalPullbackGroupoid records (IsStrictDiagramCompletion ι fixed).ι

/-- Every already-admitted completion record is recovered from its strict
display, with the original record and the original fixed identification. -/
def givenCompletionStrictification (hinj : Function.Injective ι.obj) :
    GivenCompletionStrictDisplay ι fixed records ≌ C :=
  pullbackProjectionEquivalence records (strictDiagramCompletionEquivalence ι fixed hinj)

/-- Both stages use the value of the same admitted record, with its original
fixed identification and any witness that the admissibility rule retains. -/
def givenCompletionEvaluatedStrictification (hinj : Function.Injective ι.obj)
    {E : Type e} (evaluation : C ⥤ Discrete E) (V : Set E) :
    EvaluatedFiber (CategoricalPullback.π₁ records (IsStrictDiagramCompletion ι fixed).ι ⋙
        evaluation) V ≌
      EvaluatedFiber evaluation V :=
  evaluatedPresentation (givenCompletionStrictification ι fixed records hinj) evaluation V

/-- Reading the strict display recovers the same original completion and
its originally supplied identification, via the same retained record. -/
theorem givenCompletionEvaluatedStrictification_identification
    (hinj : Function.Injective ι.obj) {E : Type e} (evaluation : C ⥤ Discrete E) (V : Set E)
    (x : EvaluatedFiber (CategoricalPullback.π₁ records (IsStrictDiagramCompletion ι fixed).ι ⋙
      evaluation) V) :
    (records.obj ((givenCompletionEvaluatedStrictification ι fixed records hinj evaluation V).functor.obj
      x).fst).iso = (records.obj x.fst.fst).iso := rfl

/-- Displaying an evaluated record keeps the original admitted record in
the first factor, including the admission witness and its completion. -/
theorem givenCompletionEvaluatedStrictification_inverse_record
    (hinj : Function.Injective ι.obj) {E : Type e} (evaluation : C ⥤ Discrete E) (V : Set E)
    (x : EvaluatedFiber evaluation V) :
    ((givenCompletionEvaluatedStrictification ι fixed records hinj evaluation V).inverse.obj
      x).fst.fst = x.fst := rfl

end SHIGURE.ConstrainedChanges
