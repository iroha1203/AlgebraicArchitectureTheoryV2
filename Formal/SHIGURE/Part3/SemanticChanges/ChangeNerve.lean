import Formal.SHIGURE.Part3.SemanticChanges.ChangeCategory
import Formal.SHIGURE.Part3.ConstrainedChanges.CategoricalPullback
import Mathlib.CategoryTheory.ComposableArrows.One
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Whiskering

/-!
# The groupoid-valued nerve of all semantic changes

Theorem 7.7 uses the core of the full functor category, so its edges need
not be invertible. The comparison with iterated 2-fiber products uses
mathlib's categorical pullback, including its gluing isomorphism.

## Implementation notes

Precomposition by simplex maps gives the complete simplicial object at
once. This avoids defining only a selection of low-degree identities.
The parenthesized gluing presentation records the last endpoint as well
as the category, allowing each next categorical pullback to use the
actual endpoint functor.
-/

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open scoped Simplicial
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe u v b bh

namespace SHIGURE.SemanticChanges

noncomputable section

variable (C : Type u) [Category.{v} C]

/-- Theorem 7.7: objects are arbitrary chains and arrows are invertible
natural transformations of chains. -/
abbrev ChangeNerveLevel (n : ℕ) := Core (ComposableArrows C n)

/-- Read a one-edge functor as an ordinary arrow. -/
def chainToArrow : ComposableArrows C 1 ⥤ Arrow C where
  obj F := Arrow.mk F.hom
  map f := Arrow.homMk (f.app 0) (f.app 1) (f.naturality _).symm
  map_id _ := Arrow.hom_ext _ _ rfl rfl
  map_comp _ _ := Arrow.hom_ext _ _ rfl rfl

/-- Build the functor on `[1]` from an arbitrary arrow and its commuting squares. -/
def arrowToChain : Arrow C ⥤ ComposableArrows C 1 where
  obj f := ComposableArrows.mk₁ f.hom
  map f := ComposableArrows.homMk₁ f.left f.right f.w.symm
  map_id _ := ComposableArrows.hom_ext₁ rfl rfl
  map_comp _ _ := ComposableArrows.hom_ext₁ rfl rfl

/-- The functor-category and arrow-category presentations have all the same
objects and comparisons. -/
theorem chainToArrow_isEquivalence : (chainToArrow C).IsEquivalence := by
  refine { faithful := ⟨fun h => ComposableArrows.hom_ext₁
    (congrArg (fun f => f.left) h) (congrArg (fun f => f.right) h)⟩,
           full := ⟨fun f => ⟨ComposableArrows.homMk₁ f.left f.right f.w.symm,
             Arrow.hom_ext _ _ rfl rfl⟩⟩,
           essSurj := ⟨fun X => ⟨ComposableArrows.mk₁ X.hom,
             ⟨Arrow.isoMk (Iso.refl _) (Iso.refl _)⟩⟩⟩ }

/-- Construction 7.4 and Theorem 7.7 use equivalent one-edge groupoids. -/
noncomputable def changeNerveOneEquivalence : ChangeNerveLevel C 1 ≌ ChangeGroupoid C :=
  letI := chainToArrow_isEquivalence C
  (chainToArrow C).asEquivalence.core

/-- Evaluate the last vertex, retaining invertible natural comparisons. -/
def nerveLast (n : ℕ) : ChangeNerveLevel C n ⥤ ModelGroupoid C :=
  ((evaluation (Fin (n + 1)) C).obj (Fin.last n)).core

/-- Theorem 7.7: all simplex maps act by precomposition on entire chains. -/
def changeNerve : SimplicialObject Cat.{v,max u v} where
  obj n := Cat.of (ChangeNerveLevel C n.unop.len)
  map f := (((whiskeringLeft _ _ C).obj
    (SimplexCategory.homEquivFunctor f.unop)).core).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Degree zero retains precisely the models and their isomorphisms. -/
theorem changeNerve_zero : Nonempty (ChangeNerveLevel C 0 ≌ ModelGroupoid C) := by
  let E := (evaluation (Fin 1) C).obj 0
  letI : E.IsEquivalence :=
    { faithful := ⟨fun h => ComposableArrows.hom_ext₀ h⟩
      full := ⟨fun f => ⟨ComposableArrows.homMk₀ f, rfl⟩⟩
      essSurj := ⟨fun X => ⟨ComposableArrows.mk₀ X, ⟨Iso.refl _⟩⟩⟩ }
  exact ⟨E.asEquivalence.core⟩

/-- The iterated 2-fiber presentation of `n+1` changes, together with its
actual last endpoint. Degree zero of the nerve is handled separately. -/
def gluedStages : (n : ℕ) → Σ D : Cat.{v,max u v}, D ⥤ ModelGroupoid C
  | 0 => ⟨Cat.of (ChangeGroupoid C), target C⟩
  | n + 1 =>
    let previous := gluedStages n
    ⟨Cat.of (CategoricalPullback previous.2 (source C)),
      CategoricalPullback.π₂ previous.2 (source C) ⋙ target C⟩

/-- The actual `n`-fold categorical pullback in Equation (7.2), for positive
`n`; all its public comparison theorems assume `n ≥ 2`. -/
abbrev GluedChanges (n : ℕ) := (gluedStages C (n - 1)).1

/-- Last endpoint of the iterated gluing presentation. -/
def gluedTarget (n : ℕ) : GluedChanges C n ⥤ ModelGroupoid C := (gluedStages C (n - 1)).2

/-- Every comparison in an iterated gluing presentation is invertible, in
the existing category structure stored by `Cat`. -/
instance gluedStagesIsGroupoid (n : ℕ) : IsGroupoid (gluedStages C n).1 := by
  induction n with
  | zero => exact inferInstanceAs (IsGroupoid (ChangeGroupoid C))
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (IsGroupoid
      (CategoricalPullback (gluedStages C n).2 (source C)))

/-- Choose inverses while preserving definitionally the category structure
already stored in the parenthesized `Cat` object. -/
instance gluedStagesGroupoid (n : ℕ) : Groupoid (gluedStages C n).1 :=
  Groupoid.ofIsGroupoid

/-- The last arrow of a simplex, including both components of every comparison square. -/
private def finalArrow (n : ℕ) : ComposableArrows C (n + 1) ⥤ Arrow C where
  obj X := Arrow.mk (X.map' n (n + 1))
  map f := Arrow.homMk (f.app _) (f.app _) (ComposableArrows.naturality' f n (n + 1)).symm
  map_id _ := Arrow.hom_ext _ _ rfl rfl
  map_comp _ _ := Arrow.hom_ext _ _ rfl rfl

/-- Removing the last vertex gives the initial segment of a simplex. -/
private abbrev initialSegment (n : ℕ) : ChangeNerveLevel C (n + 1) ⥤ ChangeNerveLevel C n :=
  (ComposableArrows.δlastFunctor : ComposableArrows C (n + 1) ⥤ _).core

/-- Cut off the last edge, retaining its common vertex with the prefix. -/
private def cutLast (n : ℕ) : ChangeNerveLevel C (n + 1) ⥤
    CategoricalPullback (nerveLast C n) (source C) where
  obj X := ⟨(initialSegment C n).obj X, (finalArrow C n).core.obj X, Iso.refl _⟩
  map f := ⟨(initialSegment C n).map f, (finalArrow C n).core.map f, by
    exact (Category.comp_id _).trans (Category.id_comp _).symm⟩
  map_id _ := CategoricalPullback.hom_ext
    ((initialSegment C n).map_id _) ((finalArrow C n).core.map_id _)
  map_comp _ _ := CategoricalPullback.hom_ext
    ((initialSegment C n).map_comp _ _) ((finalArrow C n).core.map_comp _ _)

/-- Vertexwise comparison on the old prefix and its added terminal vertex. -/
private def appendVertexIso {n : ℕ} {X Y : ComposableArrows C (n + 1)}
    (a : X.δlast ≅ Y.δlast) (b : X.right ≅ Y.right) (i : Fin (n + 2)) :
    X.obj i ≅ Y.obj i :=
  Fin.lastCases b (fun j => a.app j) i

/-- A comparison on the prefix extends uniquely after prescribing its last component. -/
private def appendComparison {n : ℕ} {X Y : ComposableArrows C (n + 1)}
    (a : X.δlast ≅ Y.δlast) (b : X.right ≅ Y.right)
    (w : X.map' n (n + 1) ≫ b.hom = a.hom.app (Fin.last n) ≫ Y.map' n (n + 1)) :
    X ≅ Y :=
  ComposableArrows.isoMk (appendVertexIso C a b) (by
    intro i hi
    by_cases h : i = n
    · subst i
      change X.map' n (n + 1) ≫ (appendVertexIso C a b (Fin.last (n + 1))).hom =
        (appendVertexIso C a b (Fin.last n).castSucc).hom ≫ _
      simpa only [appendVertexIso, Fin.lastCases_last, Fin.lastCases_castSucc] using w
    · have hi' : i + 1 < n + 1 := by omega
      change X.map' i (i + 1) ≫
        (appendVertexIso C a b (⟨i + 1, hi'⟩ : Fin (n + 1)).castSucc).hom =
        (appendVertexIso C a b (⟨i, by omega⟩ : Fin (n + 1)).castSucc).hom ≫ _
      simpa only [appendVertexIso, Fin.lastCases_castSucc] using
        (ComposableArrows.naturality' a.hom i (i + 1) (by omega) (by omega)))

/-- Append an arbitrary arrow after the terminal vertex. The two isomorphisms
record the old prefix and the new terminal vertex together with the final square. -/
private theorem exists_append {n : ℕ} (X : ComposableArrows C n) {B : C} (f : X.right ⟶ B) :
    ∃ (Y : ComposableArrows C (n + 1)) (a : Y.δlast ≅ X) (b : Y.right ≅ B),
      Y.map' n (n + 1) ≫ b.hom = (a.app (Fin.last n)).hom ≫ f := by
  induction n with
  | zero =>
    exact ⟨ComposableArrows.mk₁ f, ComposableArrows.isoMk₀ (Iso.refl _), Iso.refl _,
      (Category.comp_id _).trans (Category.id_comp _).symm⟩
  | succ n ih =>
    obtain ⟨X, A, g, rfl⟩ := ComposableArrows.precomp_surjective X
    obtain ⟨Y, a, b, w⟩ := ih X f
    let k := g ≫ (a.app 0).inv
    refine ⟨Y.precomp k, ComposableArrows.isoMkSucc (Iso.refl _) a ?_, b, w⟩
    change (g ≫ (a.app 0).inv) ≫ (a.app 0).hom = 𝟙 _ ≫ g
    simp
    exact Category.comp_id _

/-- The cut is fully faithful by vertexwise gluing and essentially surjective
by appending the last arrow composed with the given identification. -/
private theorem cutLast_isEquivalence (n : ℕ) : (cutLast C n).IsEquivalence := by
  constructor
  · constructor
    intro X Y f g h
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact congrArg (fun k => k.snd.iso.hom.right) h
    · exact congrArg (fun k => k.fst.iso.hom.app j) h
  · constructor
    intro X Y k
    let a := k.fst.iso
    let b := Arrow.rightFunc.mapIso k.snd.iso
    have hl : a.hom.app (Fin.last n) = k.snd.iso.hom.left := by
      have hw := k.w
      change _ ≫ 𝟙 _ = 𝟙 _ ≫ _ at hw
      rw [Category.comp_id, Category.id_comp] at hw
      exact congrArg (fun f => f.iso.hom) hw
    have hw : X.of.map' n (n + 1) ≫ b.hom =
        a.hom.app (Fin.last n) ≫ Y.of.map' n (n + 1) := by
      rw [hl]
      exact k.snd.iso.hom.w.symm
    let h := appendComparison C a b hw
    refine ⟨⟨h⟩, CategoricalPullback.hom_ext ?_ ?_⟩
    · apply Core.hom_ext
      apply NatTrans.ext
      funext i
      change (appendVertexIso C a b i.castSucc).hom = _
      simp only [appendVertexIso, Fin.lastCases_castSucc]
      rfl
    · apply Core.hom_ext
      apply Arrow.hom_ext
      · change (appendVertexIso C a b (Fin.last n).castSucc).hom = _
        simpa only [appendVertexIso, Fin.lastCases_castSucc] using hl
      · change (appendVertexIso C a b (Fin.last (n + 1))).hom = _
        simp only [appendVertexIso, Fin.lastCases_last]
        rfl
  · constructor
    intro X
    let θ := X.iso.hom.iso
    obtain ⟨Y, a, b, w⟩ := exists_append C X.fst.of (θ.hom ≫ X.snd.of.hom)
    let l := a.app (Fin.last n) ≪≫ θ
    refine ⟨⟨Y⟩, ⟨CategoricalPullback.mkIso (Core.isoMk a)
      (Core.isoMk (Arrow.isoMk l b ?_)) ?_⟩⟩
    · simpa [l, Category.assoc] using w.symm
    · apply Core.hom_ext
      change (a.app (Fin.last n)).hom ≫ θ.hom = 𝟙 _ ≫ l.hom
      simp [l]

/-- Replacing the left leg by an equivalent presentation preserves the
categorical pullback, including arbitrary identifications between its endpoints. -/
private def replacePrefix {A D M R : Type*} [Category* A] [Category* D] [Category* M]
    [Category* R] {S : A ⥤ M} (T : D ⥤ M) (V : R ⥤ M) (H : A ⥤ D)
    (e : H ⋙ T ≅ S) : CategoricalPullback S V ⥤ CategoricalPullback T V where
  obj X := ⟨H.obj X.fst, X.snd, e.app X.fst ≪≫ X.iso⟩
  map {X Y} f := ⟨H.map f.fst, f.snd, by
    change T.map (H.map f.fst) ≫ e.hom.app _ ≫ _ = (e.hom.app _ ≫ _) ≫ _
    rw [← Category.assoc, ← Functor.comp_map, e.hom.naturality, Category.assoc, f.w,
      Category.assoc]⟩
  map_id _ := CategoricalPullback.hom_ext (H.map_id _) rfl
  map_comp _ _ := CategoricalPullback.hom_ext (H.map_comp _ _) rfl

/-- Fullness, faithfulness and essential surjectivity of the left presentation
lift separately to the categorical pullback. -/
private theorem replacePrefix_isEquivalence {A D M R : Type*} [Category* A] [Category* D]
    [Category* M] [Category* R] {S : A ⥤ M} (T : D ⥤ M) (V : R ⥤ M) (H : A ⥤ D)
    (e : H ⋙ T ≅ S) [H.IsEquivalence] : (replacePrefix T V H e).IsEquivalence := by
  constructor
  · exact ⟨fun h => CategoricalPullback.hom_ext
      (H.map_injective (congrArg (fun f => f.fst) h)) (congrArg (fun f => f.snd) h)⟩
  · constructor
    intro X Y f
    obtain ⟨g, hg⟩ := H.map_surjective f.fst
    refine ⟨⟨g, f.snd, ?_⟩, CategoricalPullback.hom_ext hg rfl⟩
    apply (cancel_epi (e.hom.app X.fst)).mp
    have w := f.w
    change T.map f.fst ≫ e.hom.app _ ≫ _ = (e.hom.app _ ≫ _) ≫ _ at w
    rw [← hg, ← Category.assoc, ← Functor.comp_map, e.hom.naturality,
      Category.assoc, Category.assoc] at w
    exact w
  · constructor
    intro X
    let a := H.objPreimage X.fst
    let i := H.objObjPreimageIso X.fst
    refine ⟨⟨a, X.snd, (e.app a).symm ≪≫ T.mapIso i ≪≫ X.iso⟩,
      ⟨CategoricalPullback.mkIso i (Iso.refl _) ?_⟩⟩
    simp [replacePrefix]

/-- The iterated Segal comparison records its terminal vertex strictly so
the next cut can be taken at that vertex. -/
private def splitStage (C : Type u) [Category.{v} C] : (n : ℕ) →
    { S : ChangeNerveLevel C (n + 1) ⥤ (gluedStages C n).1 //
      S ⋙ (gluedStages C n).2 = nerveLast C (n + 1) }
  | 0 => ⟨(chainToArrow C).core, rfl⟩
  | n + 1 =>
    let S := splitStage C n
    ⟨cutLast C (n + 1) ⋙ replacePrefix (gluedStages C n).2 (source C) S.1 (eqToIso S.2),
      rfl⟩

/-- Each cut and each change of prefix presentation is an equivalence. -/
private theorem splitStage_isEquivalence (n : ℕ) : (splitStage C n).1.IsEquivalence := by
  induction n with
  | zero => exact (changeNerveOneEquivalence C).isEquivalence_functor
  | succ n ih =>
    letI := ih
    letI := cutLast_isEquivalence C (n + 1)
    letI := replacePrefix_isEquivalence (gluedStages C n).2 (source C)
      (splitStage C n).1 (eqToIso (splitStage C n).2)
    exact inferInstanceAs ((cutLast C (n + 1) ⋙ _).IsEquivalence)

/-- Theorem 7.7, Equation (7.2): all finite chain lengths have the stated
2-fiber presentation. The last endpoint agrees naturally. -/
theorem changeNerve_segal (n : ℕ) (hn : 2 ≤ n) :
    ∃ e : ChangeNerveLevel C n ≌ GluedChanges C n,
      Nonempty (e.functor ⋙ gluedTarget C n ≅ nerveLast C n) := by
  obtain _ | n := n
  · omega
  · letI := splitStage_isEquivalence C n
    exact ⟨(splitStage C n).1.asEquivalence, ⟨eqToIso (splitStage C n).2⟩⟩

/-- The inner face of a two-simplex composes its two actual semantic arrows. -/
theorem changeNerve_inner_face (X : ChangeNerveLevel C 2) :
    (((changeNerve C).δ (1 : Fin 3)).toFunctor.obj X).of.hom =
      X.of.map' 0 1 ≫ X.of.map' 1 2 :=
  X.of.map'_comp 0 1 2

/-- Degeneracy of a vertex inserts its semantic identity arrow. -/
theorem changeNerve_degenerate_edge (X : ChangeNerveLevel C 0) :
    (((changeNerve C).σ (0 : Fin 1)).toFunctor.obj X).of.hom = 𝟙 (X.of.obj 0) :=
  X.of.map_id _

/-- The face/face simplicial relations hold for every allowed pair of indices. -/
theorem changeNerve_face_face {n : ℕ} (i j : Fin (n + 2)) (h : i ≤ j) :
    (changeNerve C).δ j.succ ≫ (changeNerve C).δ i =
      (changeNerve C).δ i.castSucc ≫ (changeNerve C).δ j := by
  exact (changeNerve C).δ_comp_δ h

/-- Inserting identities satisfies all degeneracy/degeneracy relations. -/
theorem changeNerve_degeneracy_degeneracy {n : ℕ} (i j : Fin (n + 1)) (h : i ≤ j) :
    (changeNerve C).σ i ≫ (changeNerve C).σ j.succ =
      (changeNerve C).σ j ≫ (changeNerve C).σ i.castSucc := by
  exact ((changeNerve C).σ_comp_σ h).symm

/-- Face/degeneracy cancellation is the semantic unit law. -/
theorem changeNerve_face_degeneracy {n : ℕ} (i : Fin (n + 1)) :
    (changeNerve C).σ i ≫ (changeNerve C).δ i.castSucc = 𝟙 _ := by
  exact (changeNerve C).δ_comp_σ_self

variable {C} {D : Type u} [Category.{v} D]

/-- Transport every vertex and edge of a chain along an arbitrary semantic
functor, covering coefficient change and declaration restriction. -/
def mapNerveLevel (F : C ⥤ D) (n : ℕ) : ChangeNerveLevel C n ⥤ ChangeNerveLevel D n :=
  (F.mapComposableArrows n).core

/-- A comparison of semantic transport functors acts at every vertex of every
chain, including the coefficient unit and composition comparisons. -/
def mapNerveLevelIso {F G : C ⥤ D} (e : F ≅ G) (n : ℕ) :
    mapNerveLevel F n ≅ mapNerveLevel G n :=
  NatIso.ofComponents (fun X => Core.isoMk (isoWhiskerLeft X.of e)) (by
    intro X Y f
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    exact e.hom.naturality (f.iso.hom.app i))

/-- Identity transport on chains, with its actual vertexwise identity comparison. -/
def mapNerveLevelId (C : Type u) [Category.{v} C] (n : ℕ) :
    mapNerveLevel (𝟭 C) n ≅ 𝟭 (ChangeNerveLevel C n) :=
  NatIso.ofComponents (fun X => Core.isoMk (Functor.rightUnitor X.of)) (by
    intro X Y f
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    change f.iso.hom.app i ≫ 𝟙 _ = 𝟙 _ ≫ f.iso.hom.app i
    simp)

/-- Composition transport on chains uses the actual functor associator. -/
def mapNerveLevelComp {E : Type u} [Category.{v} E] (F : C ⥤ D) (G : D ⥤ E) (n : ℕ) :
    mapNerveLevel (F ⋙ G) n ≅ mapNerveLevel F n ⋙ mapNerveLevel G n :=
  NatIso.ofComponents (fun X => Core.isoMk (Functor.associator X.of F G).symm) (by
    intro X Y f
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    change G.map (F.map (f.iso.hom.app i)) ≫ 𝟙 _ = 𝟙 _ ≫ G.map (F.map (f.iso.hom.app i))
    simp)

/-- Transport the actual gluing isomorphisms and retain the last-endpoint
comparison. This is recursion on the number of constituent changes. -/
def gluedStageMapData (F : C ⥤ D) : (n : ℕ) →
    Σ L : (gluedStages C n).1 ⥤ (gluedStages D n).1,
      L ⋙ (gluedStages D n).2 ≅ (gluedStages C n).2 ⋙ F.core
  | 0 => ⟨mapChanges F, eqToIso (mapChanges_target F)⟩
  | n + 1 =>
    let previous := gluedStageMapData F n
    let transport := SHIGURE.ConstrainedChanges.pullbackMap previous.1 F.core (mapChanges F)
      previous.2 (eqToIso (mapChanges_source F))
    ⟨transport, NatIso.ofComponents
      (fun X => (eqToIso (mapChanges_target F)).app X.snd) (by
        intro X Y f
        exact (eqToIso (mapChanges_target F)).hom.naturality f.snd)⟩

/-- Coefficient change and context restriction act on every gluing object and
all its comparison squares. -/
def gluedMap (F : C ⥤ D) (n : ℕ) : GluedChanges C n ⥤ GluedChanges D n :=
  (gluedStageMapData F (n - 1)).1

/-- Lift a comparison and retain its naturality square at the final endpoint.
The latter is exactly the prefix-side equation needed at the next gluing. -/
private def stageIsoWithEndpoint {F G : C ⥤ D} (e : F ≅ G) : (n : ℕ) →
    {η : (gluedStageMapData F n).1 ≅ (gluedStageMapData G n).1 //
      ∀ X, (gluedStages D n).2.map (η.hom.app X) ≫ (gluedStageMapData G n).2.hom.app X =
        (gluedStageMapData F n).2.hom.app X ≫ e.core.hom.app ((gluedStages C n).2.obj X)}
  | 0 => ⟨mapChangesIso e, fun X => by
      change e.core.hom.app _ ≫ 𝟙 _ = 𝟙 _ ≫ e.core.hom.app _
      simp⟩
  | n + 1 => by
    let prev := stageIsoWithEndpoint e n
    refine ⟨NatIso.ofComponents (fun X => CategoricalPullback.mkIso
      (prev.1.app X.fst) ((mapChangesIso e).app X.snd) ?_) ?_, ?_⟩
    · change (gluedStages D n).2.map (prev.1.hom.app X.fst) ≫
          ((gluedStageMapData G n).2.hom.app X.fst ≫ G.core.map X.iso.hom ≫ 𝟙 _) =
        ((gluedStageMapData F n).2.hom.app X.fst ≫ F.core.map X.iso.hom ≫ 𝟙 _) ≫
          e.core.hom.app ((source C).obj X.snd)
      simp only [Category.comp_id, Category.assoc]
      rw [reassoc_of% (prev.2 X.fst), e.core.hom.naturality X.iso.hom]
    · intro X Y f
      exact CategoricalPullback.hom_ext (prev.1.hom.naturality f.fst)
        ((mapChangesIso e).hom.naturality f.snd)
    · intro X
      change e.core.hom.app _ ≫ 𝟙 _ = 𝟙 _ ≫ e.core.hom.app _
      simp

/-- A natural comparison of semantic functors acts at every component of the
iterated 2-fiber product, including its gluing isomorphisms. -/
def gluedStageMapIso {F G : C ⥤ D} (e : F ≅ G) (n : ℕ) :
    (gluedStageMapData F n).1 ≅ (gluedStageMapData G n).1 :=
  (stageIsoWithEndpoint e n).1

/-- The identity comparison with its final endpoint, for induction on the prefix. -/
private def stageIdWithEndpoint (C : Type u) [Category.{v} C] : (n : ℕ) →
    {η : (gluedStageMapData (𝟭 C) n).1 ≅ 𝟭 (gluedStages C n).1 //
      ∀ X, (gluedStages C n).2.map (η.hom.app X) = (gluedStageMapData (𝟭 C) n).2.hom.app X}
  | 0 => ⟨mapChangesId C, fun _ => rfl⟩
  | n + 1 => by
    let prev := stageIdWithEndpoint C n
    refine ⟨NatIso.ofComponents (fun X => CategoricalPullback.mkIso
      (prev.1.app X.fst) ((mapChangesId C).app X.snd) ?_) ?_, ?_⟩
    · change (gluedStages C n).2.map (prev.1.hom.app X.fst) ≫ X.iso.hom =
        ((gluedStageMapData (𝟭 C) n).2.hom.app X.fst ≫ X.iso.hom ≫ 𝟙 _) ≫ 𝟙 _
      simp only [Category.comp_id, prev.2]
    · intro X Y f
      exact CategoricalPullback.hom_ext (prev.1.hom.naturality f.fst)
        ((mapChangesId C).hom.naturality f.snd)
    · exact fun _ => rfl

/-- Identity transport in the parenthesized gluing presentation. -/
def gluedStageMapId (C : Type u) [Category.{v} C] (n : ℕ) :
    (gluedStageMapData (𝟭 C) n).1 ≅ 𝟭 (gluedStages C n).1 :=
  (stageIdWithEndpoint C n).1

/-- The composition comparison carries the two endpoint comparisons into the
comparison for the composite semantic functor. -/
private def stageCompWithEndpoint {E : Type u} [Category.{v} E] (F : C ⥤ D) (G : D ⥤ E) :
    (n : ℕ) → {η : (gluedStageMapData (F ⋙ G) n).1 ≅
        (gluedStageMapData F n).1 ⋙ (gluedStageMapData G n).1 //
      ∀ X, (gluedStages E n).2.map (η.hom.app X) ≫
        (gluedStageMapData G n).2.hom.app ((gluedStageMapData F n).1.obj X) ≫
        G.core.map ((gluedStageMapData F n).2.hom.app X) =
        (gluedStageMapData (F ⋙ G) n).2.hom.app X}
  | 0 => ⟨mapChangesComp F G, fun X => by
      change 𝟙 _ ≫ 𝟙 _ ≫ G.core.map (𝟙 _) = 𝟙 _
      simp⟩
  | n + 1 => by
    let prev := stageCompWithEndpoint F G n
    refine ⟨NatIso.ofComponents (fun X => CategoricalPullback.mkIso
      (prev.1.app X.fst) ((mapChangesComp F G).app X.snd) ?_) ?_, ?_⟩
    · change (gluedStages E n).2.map (prev.1.hom.app X.fst) ≫
          ((gluedStageMapData G n).2.hom.app ((gluedStageMapData F n).1.obj X.fst) ≫
          G.core.map ((gluedStageMapData F n).2.hom.app X.fst ≫ F.core.map X.iso.hom ≫ 𝟙 _) ≫
          𝟙 _) =
        ((gluedStageMapData (F ⋙ G) n).2.hom.app X.fst ≫ G.core.map (F.core.map X.iso.hom) ≫ 𝟙 _) ≫
          𝟙 _
      simp only [Category.comp_id, Functor.map_comp]
      rw [reassoc_of% (prev.2 X.fst)]
    · intro X Y f
      exact CategoricalPullback.hom_ext (prev.1.hom.naturality f.fst)
        ((mapChangesComp F G).hom.naturality f.snd)
    · intro X
      change 𝟙 _ ≫ 𝟙 _ ≫ G.core.map (𝟙 _) = 𝟙 _
      simp

/-- Composition transport in the parenthesized gluing presentation. -/
def gluedStageMapComp {E : Type u} [Category.{v} E] (F : C ⥤ D) (G : D ⥤ E) (n : ℕ) :
    (gluedStageMapData (F ⋙ G) n).1 ≅ (gluedStageMapData F n).1 ⋙ (gluedStageMapData G n).1 :=
  (stageCompWithEndpoint F G n).1

/-- Along a split chain the endpoint comparison is the equality identifying
its terminal vertex. Retaining this equation makes the next gluing square commute. -/
private def splitMapData (F : C ⥤ D) : (n : ℕ) →
    { q : mapNerveLevel F (n + 1) ⋙ (splitStage D n).1 ≅
        (splitStage C n).1 ⋙ (gluedStageMapData F n).1 //
      ∀ X, (gluedStages D n).2.map (q.hom.app X) ≫
        (gluedStageMapData F n).2.hom.app ((splitStage C n).1.obj X) ≫
        F.core.map ((eqToIso (splitStage C n).2).hom.app X) =
        (eqToIso (splitStage D n).2).hom.app ((mapNerveLevel F (n + 1)).obj X) }
  | 0 => ⟨Iso.refl _, fun X => by simp [splitStage, gluedStageMapData]⟩
  | n + 1 => by
    let q := splitMapData F n
    let comp (X : ChangeNerveLevel C (n + 2)) :
        ((mapNerveLevel F (n + 2) ⋙ (splitStage D (n + 1)).1).obj X) ≅
          (((splitStage C (n + 1)).1 ⋙ (gluedStageMapData F (n + 1)).1).obj X) :=
      CategoricalPullback.mkIso (q.1.app ((initialSegment C (n + 1)).obj X)) (Iso.refl _)
        (by
          have h := q.2 ((initialSegment C (n + 1)).obj X)
          simp only [eqToIso.hom, eqToHom_app] at h
          simp [splitStage, replacePrefix, cutLast, gluedStageMapData]
          exact (congrArg (fun t => (gluedStages D n).2.map
            (q.1.hom.app ((initialSegment C (n + 1)).obj X)) ≫
            (gluedStageMapData F n).2.hom.app
              ((splitStage C n).1.obj ((initialSegment C (n + 1)).obj X)) ≫ t)
            (Category.comp_id _)).trans h)
    refine ⟨NatIso.ofComponents comp ?_, ?_⟩
    · intro X Y f
      apply CategoricalPullback.hom_ext
      · exact q.1.hom.naturality ((initialSegment C (n + 1)).map f)
      · change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
        simp
        rfl
    · intro X
      change (target D).map (𝟙 _) ≫ _ = _
      simp [gluedStageMapData, splitStage]
      rfl

/-- Theorem 7.7's Segal equivalence is natural for every semantic functor,
including coefficient change and declaration restriction. -/
theorem changeNerve_segal_natural (F : C ⥤ D) (n : ℕ) (hn : 2 ≤ n) :
    ∃ (eC : ChangeNerveLevel C n ≌ GluedChanges C n)
      (eD : ChangeNerveLevel D n ≌ GluedChanges D n),
      Nonempty (mapNerveLevel F n ⋙ eD.functor ≅ eC.functor ⋙ gluedMap F n) := by
  obtain _ | n := n
  · omega
  · letI := splitStage_isEquivalence C n
    letI := splitStage_isEquivalence D n
    exact ⟨(splitStage C n).1.asEquivalence, (splitStage D n).1.asEquivalence,
      ⟨(splitMapData F n).1⟩⟩

/-- The complete coefficient/context pseudofunctor on `n`-chains, retaining
all unit and composition comparisons vertexwise. -/
def nerveFamily {B : Type b} [Category.{bh} B]
    (P : Pseudofunctor (LocallyDiscrete B) Cat.{v,u}) (n : ℕ) :
    Pseudofunctor (LocallyDiscrete B) Cat.{v,max u v} := by
  refine LocallyDiscrete.mkPseudofunctor
    (fun b => Cat.of (ChangeNerveLevel (P.obj (.mk b)) n))
    (fun f => (mapNerveLevel (P.map f.toLoc).toFunctor n).toCatHom)
    (fun b => Cat.Hom.isoMk (mapNerveLevelIso (Cat.Hom.toNatIso (P.mapId (.mk b))) n ≪≫
      mapNerveLevelId _ n))
    (fun f g => Cat.Hom.isoMk
      (mapNerveLevelIso (Cat.Hom.toNatIso (P.mapComp f.toLoc g.toLoc)) n ≪≫
        mapNerveLevelComp _ _ n)) ?_ ?_ ?_
  · intro b₀ b₁ b₂ b₃ f g h
    have hc := P.map₂_associator f.toLoc g.toLoc h.toLoc
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext X
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    simpa [mapNerveLevelIso, mapNerveLevelComp, mapNerveLevel,
      Bicategory.Strict.associator_eqToIso, PrelaxFunctor.map₂_eqToHom] using
      congrArg (fun η => η.toNatTrans.app (X.of.obj i)) hc.symm
  · intro b₀ b₁ f
    have hc := P.map₂_left_unitor f.toLoc
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext X
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    simpa [mapNerveLevelIso, mapNerveLevelId, mapNerveLevelComp, mapNerveLevel,
      Bicategory.Strict.leftUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom] using
      congrArg (fun η => η.toNatTrans.app (X.of.obj i)) hc.symm
  · intro b₀ b₁ f
    have hc := P.map₂_right_unitor f.toLoc
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext X
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    simpa [mapNerveLevelIso, mapNerveLevelId, mapNerveLevelComp, mapNerveLevel,
      Bicategory.Strict.rightUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom] using
      congrArg (fun η => η.toNatTrans.app (X.of.obj i)) hc.symm

/-- Project equality transport in the categorical pullback onto its prefix. -/
private theorem stage_eqToHom_fst {A B Z : Type*} [Category* A] [Category* B] [Category* Z]
    {L : A ⥤ Z} {R : B ⥤ Z} {x y : CategoricalPullback L R} (h : x = y) :
    (eqToHom h).fst = eqToHom (congrArg (fun x : CategoricalPullback L R => x.fst) h) := by
  cases h
  rfl

/-- Project equality transport in the categorical pullback onto its final edge. -/
private theorem stage_eqToHom_snd {A B Z : Type*} [Category* A] [Category* B] [Category* Z]
    {L : A ⥤ Z} {R : B ⥤ Z} {x y : CategoricalPullback L R} (h : x = y) :
    (eqToHom h).snd = eqToHom (congrArg (fun x : CategoricalPullback L R => x.snd) h) := by
  cases h
  rfl

/-- Induction for a law whose two successor components are the prefix law
and the original one-edge law. -/
private theorem stageLawInduction {motive : ℕ → Prop} (zero : motive 0)
    (succ : ∀ k, motive k → motive 0 → motive (k + 1)) (k : ℕ) : motive k := by
  induction k with
  | zero => exact zero
  | succ k ih => exact succ k ih zero

/-- The coefficient and context action on a stage indexed by the number of gluings. -/
private def gluedFamilyStage {B : Type b} [Category.{bh} B]
    (P : Pseudofunctor (LocallyDiscrete B) Cat.{v,u}) (k : ℕ) :
    Pseudofunctor (LocallyDiscrete B) Cat.{v,max u v} := by
  refine LocallyDiscrete.mkPseudofunctor
    (fun b => (gluedStages (P.obj (.mk b)) k).1)
    (fun f => (gluedStageMapData (P.map f.toLoc).toFunctor k).1.toCatHom)
    (fun b => Cat.Hom.isoMk
      (gluedStageMapIso (Cat.Hom.toNatIso (P.mapId (.mk b))) k ≪≫ gluedStageMapId _ k))
    (fun f g => Cat.Hom.isoMk
      (gluedStageMapIso (Cat.Hom.toNatIso (P.mapComp f.toLoc g.toLoc)) k ≪≫
        gluedStageMapComp _ _ k)) ?_ ?_ ?_
  · intro b₀ b₁ b₂ b₃ f g h
    induction k using stageLawInduction with
    | zero => exact ((changeFamily P).map₂_associator f.toLoc g.toLoc h.toLoc).symm
    | succ k prior edge =>
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext X
      apply CategoricalPullback.hom_ext
      · simp only [Cat.eqToHom_app]
        refine Eq.trans ?_ (stage_eqToHom_fst
          (L := (gluedStages _ k).2) (R := source _) _).symm
        simpa only [Cat.eqToHom_app] using
          congrArg (fun η => η.toNatTrans.app X.fst) prior
      · simp only [Cat.eqToHom_app]
        refine Eq.trans ?_ (stage_eqToHom_snd
          (L := (gluedStages _ k).2) (R := source _) _).symm
        simpa only [Cat.eqToHom_app] using
          congrArg (fun η => η.toNatTrans.app X.snd) edge
  · intro b₀ b₁ f
    induction k using stageLawInduction with
    | zero => exact ((changeFamily P).map₂_left_unitor f.toLoc).symm
    | succ k prior edge =>
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext X
      apply CategoricalPullback.hom_ext
      · simp only [Cat.eqToHom_app]
        refine Eq.trans ?_ (stage_eqToHom_fst
          (L := (gluedStages _ k).2) (R := source _) _).symm
        simpa only [Cat.eqToHom_app] using
          congrArg (fun η => η.toNatTrans.app X.fst) prior
      · simp only [Cat.eqToHom_app]
        refine Eq.trans ?_ (stage_eqToHom_snd
          (L := (gluedStages _ k).2) (R := source _) _).symm
        simpa only [Cat.eqToHom_app] using
          congrArg (fun η => η.toNatTrans.app X.snd) edge
  · intro b₀ b₁ f
    induction k using stageLawInduction with
    | zero => exact ((changeFamily P).map₂_right_unitor f.toLoc).symm
    | succ k prior edge =>
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext X
      apply CategoricalPullback.hom_ext
      · simp only [Cat.eqToHom_app]
        refine Eq.trans ?_ (stage_eqToHom_fst
          (L := (gluedStages _ k).2) (R := source _) _).symm
        simpa only [Cat.eqToHom_app] using
          congrArg (fun η => η.toNatTrans.app X.fst) prior
      · simp only [Cat.eqToHom_app]
        refine Eq.trans ?_ (stage_eqToHom_snd
          (L := (gluedStages _ k).2) (R := source _) _).symm
        simpa only [Cat.eqToHom_app] using
          congrArg (fun η => η.toNatTrans.app X.snd) edge

/-- The corresponding complete pseudofunctor on the actual iterated
2-fiber products, transporting every gluing comparison. -/
def gluedFamily {B : Type b} [Category.{bh} B]
    (P : Pseudofunctor (LocallyDiscrete B) Cat.{v,u}) (n : ℕ) :
    Pseudofunctor (LocallyDiscrete B) Cat.{v,max u v} :=
  gluedFamilyStage P (n - 1)

/-- At a single vertex the strong unit equation is the unit comparison of
the coefficient action composed with the identity vertex comparisons. -/
private theorem split_unit_vertex {X Y : C} (a : X ⟶ Y) :
    𝟙 _ ≫ (a ≫ 𝟙 _) = (a ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ := by simp

/-- At a vertex the strong composition equation uses functoriality of the
identity arrow in the last coefficient functor. -/
private theorem split_comp_vertex {E : Type u} [Category.{v} E]
    (G : D ⥤ E) {X : E} {Y : D} (a : X ⟶ G.obj Y) :
    𝟙 _ ≫ (a ≫ 𝟙 _) =
      (a ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ G.map (𝟙 Y) ≫ 𝟙 _ := by simp

/-- Theorem 7.7's full pseudonaturality statement. A single coherent strong
transformation has equivalence components over every base object, rather
than unrelated choices of an equivalence for each base arrow. -/
theorem changeNerve_segal_pseudonatural {B : Type b} [Category.{bh} B]
    (P : Pseudofunctor (LocallyDiscrete B) Cat.{v,u}) (n : ℕ) (hn : 2 ≤ n) :
    ∃ e : nerveFamily P n ⟶ gluedFamily P n,
      (∀ b : B, ((e.app (.mk b)).toFunctor).IsEquivalence) ∧
      (∀ b : B, Nonempty ((e.app (.mk b)).toFunctor ⋙ gluedTarget (P.obj (.mk b)) n ≅
        nerveLast (P.obj (.mk b)) n)) := by
  obtain _ | k := n
  · omega
  · let e : (nerveFamily P (k + 1)).StrongTrans (gluedFamily P (k + 1)) :=
      { app := fun X => (splitStage (P.obj X) k).1.toCatHom
        naturality := fun f => Cat.Hom.isoMk (splitMapData (P.map f).toFunctor k).1
        naturality_naturality := by
          intro a b f g η
          obtain rfl := obj_ext_of_isDiscrete η
          rw [show η = 𝟙 _ from Subsingleton.elim _ _]
          simp
        naturality_id := by
          intro X
          apply Cat.Hom₂.ext
          apply NatTrans.ext
          funext A
          clear hn
          induction k with
          | zero =>
            apply Core.hom_ext
            apply Arrow.hom_ext
            · exact split_unit_vertex ((P.mapId X).hom.toNatTrans.app (A.of.obj 0))
            · exact split_unit_vertex ((P.mapId X).hom.toNatTrans.app (A.of.obj 1))
          | succ k ih =>
            apply CategoricalPullback.hom_ext
            · exact ih ((initialSegment (P.obj X) (k + 1)).obj A)
            · apply Core.hom_ext
              apply Arrow.hom_ext
              · exact split_unit_vertex ((P.mapId X).hom.toNatTrans.app (A.of.obj' (k + 1)))
              · exact split_unit_vertex ((P.mapId X).hom.toNatTrans.app A.of.right)
        naturality_comp := by
          intro X Y Z f g
          apply Cat.Hom₂.ext
          apply NatTrans.ext
          funext A
          clear hn
          induction k with
          | zero =>
            apply Core.hom_ext
            apply Arrow.hom_ext
            · exact split_comp_vertex (P.map g).toFunctor ((P.mapComp f g).hom.toNatTrans.app (A.of.obj 0))
            · exact split_comp_vertex (P.map g).toFunctor ((P.mapComp f g).hom.toNatTrans.app (A.of.obj 1))
          | succ k ih =>
            apply CategoricalPullback.hom_ext
            · exact ih ((initialSegment (P.obj X) (k + 1)).obj A)
            · apply Core.hom_ext
              apply Arrow.hom_ext
              · exact split_comp_vertex (P.map g).toFunctor
                  ((P.mapComp f g).hom.toNatTrans.app (A.of.obj' (k + 1)))
              · exact split_comp_vertex (P.map g).toFunctor
                  ((P.mapComp f g).hom.toNatTrans.app A.of.right) }
    exact ⟨e, fun b => splitStage_isEquivalence _ k,
      fun b => ⟨eqToIso (splitStage (P.obj (.mk b)) k).2⟩⟩

/-- Theorem 7.7's naturality holds for every simplex map, hence simultaneously
for every face and degeneracy. -/
theorem mapNerveLevel_naturality (F : C ⥤ D) {m n : SimplexCategory}
    (f : m ⟶ n) :
    mapNerveLevel F n.len ⋙ ((changeNerve D).map f.op).toFunctor =
      ((changeNerve C).map f.op).toFunctor ⋙ mapNerveLevel F m.len := by
  rfl

/-- Changing the base twice gives the same image of every finite chain. -/
theorem mapNerveLevel_comp {E : Type u} [Category.{v} E]
    (F : C ⥤ D) (G : D ⥤ E) (n : ℕ) :
    mapNerveLevel (F ⋙ G) n = mapNerveLevel F n ⋙ mapNerveLevel G n := by
  rfl

/-- No invertibility hypothesis is placed on an edge object of the nerve. -/
def arbitraryEdge {A B : C} (h : A ⟶ B) : ChangeNerveLevel C 1 :=
  ⟨ComposableArrows.mk₁ h⟩

end

end SHIGURE.SemanticChanges
