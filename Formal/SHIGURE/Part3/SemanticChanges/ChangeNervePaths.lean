import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveBase
import Formal.SHIGURE.Part3.ConstrainedChanges.GeneralChangePaths

/-! # All-degree comparison with witnessed paths

Theorem 7.7 and §8.4 are connected by explicit functors in both directions.
The forward functor reads the actual adjacent arrows of a finite diagram.
The inverse inserts every specified endpoint identification before composing.

## Implementation notes

The existing finite-indexed `GeneralChangePath` retains independent object and
morphism universes. Its comparison with the nerve therefore does not require
a recursively universe-fixed category of spines. The unit has identity vertex
components; the counit uses the original source and target identifications on
each original edge. In particular, the inverse comparison is not selected from
an essential-surjectivity witness.
-/

universe u v w z

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory CategoryTheory.Limits SHIGURE.ConstrainedChanges

variable (C : Type u) [Category.{v} C]

/-- The path presentation of a nerve level, using all actual changes as rules. -/
abbrev ChangeNervePaths (n : ℕ) := GeneralChangePath (𝟭 (ChangeGroupoid C)) n

/-- Read every vertex and actual adjacent arrow of a finite diagram.
The endpoint identifications in this canonical presentation are identities. -/
def changeNerveToPaths (n : ℕ) : ChangeNerveGroupoid C n ⥤ ChangeNervePaths C n where
  obj X :=
    { vertex := fun i => ⟨X.of.obj i⟩
      edge := fun i => change C (changeNerveEdge X i.castSucc i.succ (by
        change i.val ≤ i.val + 1
        exact Nat.le_succ i.val))
      sourceIso := fun _ => Iso.refl _
      targetIso := fun _ => Iso.refl _ }
  map {X Y} f :=
    { vertex := fun i => ⟨f.iso.app i⟩
      edge := fun i => ⟨Arrow.isoMk (f.iso.app i.castSucc) (f.iso.app i.succ)
        ((changeNerveEdge_comparison f i.castSucc i.succ (by
          change i.val ≤ i.val + 1
          exact Nat.le_succ i.val)).symm)⟩
      source_comm := by
        intro i
        change (f.iso.app i.castSucc).hom ≫ 𝟙 _ = 𝟙 _ ≫ (f.iso.app i.castSucc).hom
        simp only [Category.comp_id, Category.id_comp]
      target_comm := by
        intro i
        change (f.iso.app i.succ).hom ≫ 𝟙 _ = 𝟙 _ ≫ (f.iso.app i.succ).hom
        simp only [Category.comp_id, Category.id_comp] }
  map_id X := by
    apply GeneralChangePathHom.ext
    · funext i; apply Core.hom_ext; rfl
    · funext i; apply Core.hom_ext; apply Arrow.hom_ext <;> rfl
  map_comp f g := by
    apply GeneralChangePathHom.ext
    · funext i; apply Core.hom_ext; rfl
    · funext i; apply Core.hom_ext; apply Arrow.hom_ext <;> rfl

/-- Insert all source and target identifications, retaining all comparisons. -/
def changePathsToNerve (n : ℕ) : ChangeNervePaths C n ⥤ ChangeNerveGroupoid C n :=
  Core.functorToCore (generalPathDiagram (𝟭 (ChangeGroupoid C)) n)

/-- The canonical path has exactly the original vertex at every position. -/
@[simp] theorem changeNerveToPaths_vertex (n : ℕ) (X : ChangeNerveGroupoid C n)
    (i : Fin (n + 1)) : ((changeNerveToPaths C n).obj X).vertex i = ⟨X.of.obj i⟩ := rfl

/-- The forward comparison retains the component at every vertex. -/
@[simp] theorem changeNerveToPaths_map_vertex (n : ℕ) {X Y : ChangeNerveGroupoid C n}
    (f : X ⟶ Y) (i : Fin (n + 1)) :
    ((changeNerveToPaths C n).map f).vertex i = CoreHom.mk (f.iso.app i) := rfl

/-- Restoring a diagram preserves the supplied model at every vertex. -/
@[simp] theorem changePathsToNerve_vertex (n : ℕ) (x : ChangeNervePaths C n)
    (i : Fin (n + 1)) : ((changePathsToNerve C n).obj x).of.obj i = (x.vertex i).of := rfl

/-- The restored adjacent arrow includes both supplied endpoint identifications. -/
@[simp] theorem changePathsToNerve_adjacent (n : ℕ) (x : ChangeNervePaths C n)
    (i : Fin n) :
    changeNerveEdge ((changePathsToNerve C n).obj x) i.castSucc i.succ (by
      change i.val ≤ i.val + 1
      exact Nat.le_succ i.val) =
      x.adjacent i := by
  change (ComposableArrows.mkOfObjOfMapSucc (fun j => (x.vertex j).of) x.adjacent).map'
    i.val (i.val + 1) = x.adjacent i
  exact ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i.val i.isLt

/-- The actual arrow of a canonical path is the original adjacent semantic map. -/
@[simp] theorem changeNerveToPaths_adjacent (n : ℕ) (X : ChangeNerveGroupoid C n)
    (i : Fin n) :
    ((changeNerveToPaths C n).obj X).adjacent i =
      changeNerveEdge X i.castSucc i.succ (by
        change i.val ≤ i.val + 1
        exact Nat.le_succ i.val) := by
  change 𝟙 _ ≫ changeNerveEdge X i.castSucc i.succ _ ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- The normalization diagram is compared with the original by identity
components, using the adjacent-arrow formula of `mkOfObjOfMapSucc`. -/
def changeNervePathsDiagramIso (n : ℕ) (X : ChangeNerveGroupoid C n) :
    X.of ≅ ((changePathsToNerve C n).obj ((changeNerveToPaths C n).obj X)).of :=
  ComposableArrows.isoMk (fun _ => Iso.refl _) (by
    intro i hi
    change changeNerveEdge X (⟨i, hi⟩ : Fin n).castSucc (⟨i, hi⟩ : Fin n).succ _ ≫ 𝟙 _ =
      𝟙 _ ≫ changeNerveEdge
        ((changePathsToNerve C n).obj ((changeNerveToPaths C n).obj X))
        (⟨i, hi⟩ : Fin n).castSucc (⟨i, hi⟩ : Fin n).succ _
    rw [Category.comp_id, Category.id_comp, changePathsToNerve_adjacent,
      changeNerveToPaths_adjacent])

/-- Explicit all-degree unit: every original chain comparison is retained. -/
def changeNervePathsUnitIso (n : ℕ) :
    𝟭 (ChangeNerveGroupoid C n) ≅ changeNerveToPaths C n ⋙ changePathsToNerve C n :=
  NatIso.ofComponents (fun X => Core.isoMk (changeNervePathsDiagramIso C n X)) (by
    intro X Y f
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    change (f.iso.app i).hom ≫ 𝟙 _ = 𝟙 _ ≫ (f.iso.app i).hom
    simp only [Category.comp_id, Category.id_comp])

/-- Normalization returns to the original path using its actual endpoint
identifications and original edge witnesses. -/
def changeNervePathsCounitHom (n : ℕ) (x : ChangeNervePaths C n) :
    (changeNerveToPaths C n).obj ((changePathsToNerve C n).obj x) ⟶ x where
  vertex := fun _ => 𝟙 _
  edge := fun i => ⟨Arrow.isoMk (x.sourceIso i) (x.targetIso i).symm (by
    change (x.sourceIso i).hom ≫ (x.edge i).of.hom =
      changeNerveEdge ((changePathsToNerve C n).obj x) i.castSucc i.succ _ ≫
        (x.targetIso i).inv
    rw [changePathsToNerve_adjacent]
    change (x.sourceIso i).hom ≫ (x.edge i).of.hom =
      ((x.sourceIso i).hom ≫ (x.edge i).of.hom ≫ (x.targetIso i).hom) ≫ (x.targetIso i).inv
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id])⟩
  source_comm := by
    intro i
    change 𝟙 _ ≫ (x.sourceIso i).hom = 𝟙 _ ≫ (x.sourceIso i).hom
    rfl
  target_comm := by
    intro i
    change (x.targetIso i).inv ≫ (x.targetIso i).hom = 𝟙 _ ≫ 𝟙 _
    simp only [Iso.inv_hom_id, Category.id_comp]

/-- The counit is natural in every original vertex and edge comparison. -/
def changeNervePathsCounitIso (n : ℕ) :
    changePathsToNerve C n ⋙ changeNerveToPaths C n ≅ 𝟭 (ChangeNervePaths C n) :=
  NatIso.ofComponents (fun x => asIso (changeNervePathsCounitHom C n x)) (by
    intro x y f
    apply GeneralChangePathHom.ext
    · funext i
      apply Core.hom_ext
      change (f.vertex i).iso.hom ≫ 𝟙 _ = 𝟙 _ ≫ (f.vertex i).iso.hom
      simp only [Category.comp_id, Category.id_comp]
    · funext i
      apply Core.hom_ext
      apply Arrow.hom_ext
      · exact f.source_comm i
      · change (f.vertex i.succ).iso.hom ≫ (y.targetIso i).inv =
          (x.targetIso i).inv ≫ (f.edge i).iso.hom.right
        apply (cancel_mono (y.targetIso i).hom).mp
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        have h := f.target_comm i
        change (f.edge i).iso.hom.right ≫ (y.targetIso i).hom =
          (x.targetIso i).hom ≫ (f.vertex i.succ).iso.hom at h
        rw [h]
        simp only [Iso.inv_hom_id_assoc])

/-- Theorem 7.7 / §8.4: for every degree, finite diagrams and witnessed paths
are equivalent, with explicit object, comparison, unit, and counit maps. -/
def changeNervePathsEquivalence (n : ℕ) :
    ChangeNerveGroupoid C n ≌ GeneralChangePath (𝟭 (ChangeGroupoid C)) n where
  functor := changeNerveToPaths C n
  inverse := changePathsToNerve C n
  unitIso := changeNervePathsUnitIso C n
  counitIso := changeNervePathsCounitIso C n
  functor_unitIso_comp X := by
    apply GeneralChangePathHom.ext
    · funext i
      apply Core.hom_ext
      change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
      exact Category.id_comp _
    · funext i
      apply Core.hom_ext
      apply Arrow.hom_ext <;>
        change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ <;>
        exact Category.id_comp _

/-- Every long composite, not only adjacent arrows, survives normalization. -/
theorem changeNerveToPaths_longEdge (n : ℕ) (X : ChangeNerveGroupoid C n)
    (i j : Fin (n + 1)) (h : i ≤ j) :
    changeNerveEdge ((changePathsToNerve C n).obj ((changeNerveToPaths C n).obj X)) i j h =
      changeNerveEdge X i j h := by
  have w := (changeNervePathsDiagramIso C n X).hom.naturality (homOfLE h)
  change changeNerveEdge X i j h ≫ 𝟙 _ = 𝟙 _ ≫
    changeNerveEdge ((changePathsToNerve C n).obj ((changeNerveToPaths C n).obj X)) i j h at w
  simpa only [Category.comp_id, Category.id_comp] using w.symm

/-- The all-degree long-edge functor uses actual composition in the semantic category. -/
def changeNerveLongEdge (n : ℕ) : ChangeNerveGroupoid C n ⥤ ChangeGroupoid C :=
  (diagramLongArrow n).core

/-- Section 8.4: every permitted-rule path defines a nerve chain by inserting
its specified endpoint identifications. All original path comparisons map to
their complete vertexwise natural isomorphisms. -/
def generalPathToChangeNerve {E : Type w} [Groupoid.{z} E]
    (F : E ⥤ ChangeGroupoid C) (n : ℕ) :
    GeneralChangePath F n ⥤ ChangeNerveGroupoid C n :=
  Core.functorToCore (generalPathDiagram F n)

/-- Section 8.4 evaluates a witnessed path by the actual long edge of its
associated nerve chain, with equality on every comparison as well as objects. -/
theorem generalPathToChangeNerve_evaluate {E : Type w} [Groupoid.{z} E]
    (F : E ⥤ ChangeGroupoid C) (n : ℕ) :
    generalPathToChangeNerve C F n ⋙ changeNerveLongEdge C n = generalPathEvaluate F n := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply Core.hom_ext
  apply Arrow.hom_ext <;> rfl

/-- The path equivalence commutes with the full composite-change functors,
including all source and target comparison components. -/
def changeNervePathsEvaluateIso (n : ℕ) :
    changeNerveToPaths C n ⋙ generalPathEvaluate (𝟭 (ChangeGroupoid C)) n ≅
      changeNerveLongEdge C n :=
  NatIso.ofComponents (fun X =>
    Core.isoMk ((diagramLongArrow n).mapIso (changeNervePathsDiagramIso C n X).symm)) (by
      intro X Y f
      apply Core.hom_ext
      apply Arrow.hom_ext
      · change (f.iso.app 0).hom ≫ 𝟙 _ = 𝟙 _ ≫ (f.iso.app 0).hom
        simp only [Category.comp_id, Category.id_comp]
      · change (f.iso.app (Fin.last n)).hom ≫ 𝟙 _ =
          𝟙 _ ≫ (f.iso.app (Fin.last n)).hom
        simp only [Category.comp_id, Category.id_comp])

/-- Every degree is a genuine iterated two-fiber step with all specified
intermediate isomorphisms, through the explicit path equivalence. -/
theorem changeNervePaths_step_equivalence (n : ℕ) :
    Nonempty (ChangeNerveGroupoid C (n + 1) ≌
      CategoricalPullback (generalPathTarget (𝟭 (ChangeGroupoid C)) n)
        ((𝟭 (ChangeGroupoid C)) ⋙ source C)) := by
  obtain ⟨q⟩ := generalPath_step_equivalence (𝟭 (ChangeGroupoid C)) n
  exact ⟨(changeNervePathsEquivalence C (n + 1)).trans q⟩

/-- The counit retains the original source identification on every edge. -/
@[simp] theorem changeNervePathsCounit_source (n : ℕ) (x : ChangeNervePaths C n) (i : Fin n) :
    ((changeNervePathsCounitHom C n x).edge i).iso.hom.left = (x.sourceIso i).hom := rfl

/-- The counit retains the inverse of the original target identification on every edge. -/
@[simp] theorem changeNervePathsCounit_target (n : ℕ) (x : ChangeNervePaths C n) (i : Fin n) :
    ((changeNervePathsCounitHom C n x).edge i).iso.hom.right = (x.targetIso i).inv := rfl

end SHIGURE.SemanticChanges
