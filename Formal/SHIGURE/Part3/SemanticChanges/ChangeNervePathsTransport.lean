import Formal.SHIGURE.Part3.SemanticChanges.ChangeNervePaths

/-! # Naturality of the nerve/path equivalence

Theorem 7.7 and §8.4 commute with any functor between semantic categories.
The witnessed-path map is the existing `generalPathMap`, specialized to the
identity rule presentations. Its semantic comparison is an identity natural
isomorphism supplied by functor composition, rather than an extra premise.
The canonical-path and reconstructed-diagram squares have identity components
at every vertex and retain the actual maps of all edge comparisons.
-/

universe u v w z

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory SHIGURE.ConstrainedChanges

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D]

/-- Actual semantic transport on witnessed paths, using `generalPathMap` and
the identity comparison between the two identity rule presentations. -/
def changeNervePathsMap (B : C ⥤ D) (n : ℕ) :
    ChangeNervePaths C n ⥤ ChangeNervePaths D n :=
  generalPathMap (𝟭 (ChangeGroupoid C)) (𝟭 (ChangeGroupoid D)) B
    (mapChanges B) (Iso.refl (mapChanges B)) n

/-- Every transported path vertex is the actual image of the supplied model. -/
@[simp] theorem changeNervePathsMap_vertex (B : C ⥤ D) (n : ℕ)
    (x : ChangeNervePaths C n) (i : Fin (n + 1)) :
    ((changeNervePathsMap B n).obj x).vertex i = B.core.obj (x.vertex i) := rfl

/-- Transport retains each original edge as its actual semantic image. -/
@[simp] theorem changeNervePathsMap_edge (B : C ⥤ D) (n : ℕ)
    (x : ChangeNervePaths C n) (i : Fin n) :
    ((changeNervePathsMap B n).obj x).edge i = (mapChanges B).obj (x.edge i) := rfl

/-- Every vertex comparison is transported by the supplied semantic functor. -/
@[simp] theorem changeNervePathsMap_map_vertex (B : C ⥤ D) (n : ℕ)
    {x y : ChangeNervePaths C n} (f : x ⟶ y) (i : Fin (n + 1)) :
    ((changeNervePathsMap B n).map f).vertex i = B.core.map (f.vertex i) := rfl

/-- Every original edge comparison is transported, with both endpoint components. -/
@[simp] theorem changeNervePathsMap_map_edge (B : C ⥤ D) (n : ℕ)
    {x y : ChangeNervePaths C n} (f : x ⟶ y) (i : Fin n) :
    ((changeNervePathsMap B n).map f).edge i = (mapChanges B).map (f.edge i) := rfl

/-- The original source identification is carried to its actual image. -/
@[simp] theorem changeNervePathsMap_sourceIso_hom (B : C ⥤ D) (n : ℕ)
    (x : ChangeNervePaths C n) (i : Fin n) :
    (((changeNervePathsMap B n).obj x).sourceIso i).hom = B.map (x.sourceIso i).hom := by
  change B.map (x.sourceIso i).hom ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- The original target identification is carried to its actual image. -/
@[simp] theorem changeNervePathsMap_targetIso_hom (B : C ⥤ D) (n : ℕ)
    (x : ChangeNervePaths C n) (i : Fin n) :
    (((changeNervePathsMap B n).obj x).targetIso i).hom = B.map (x.targetIso i).hom := by
  change 𝟙 _ ≫ B.map (x.targetIso i).hom = _
  exact Category.id_comp _

/-- Inserting the transported endpoint identifications gives the actual image
of the original adjacent semantic arrow. -/
@[simp] theorem changeNervePathsMap_adjacent (B : C ⥤ D) (n : ℕ)
    (x : ChangeNervePaths C n) (i : Fin n) :
    ((changeNervePathsMap B n).obj x).adjacent i = B.map (x.adjacent i) := by
  change (B.map (x.sourceIso i).hom ≫ 𝟙 _) ≫ B.map (x.edge i).of.hom ≫
      (𝟙 _ ≫ B.map (x.targetIso i).hom) =
    B.map ((x.sourceIso i).hom ≫ (x.edge i).of.hom ≫ (x.targetIso i).hom)
  simp only [Category.comp_id, Category.id_comp, B.map_comp]

/-- Canonical paths commute with semantic transport using identity comparisons
on every vertex and every actual adjacent arrow. -/
def changeNervePathsNaturalityHom (B : C ⥤ D) (n : ℕ) (X : ChangeNerveGroupoid C n) :
    (changeNervePathsMap B n).obj ((changeNerveToPaths C n).obj X) ⟶
      (changeNerveToPaths D n).obj ((changeNerveMap B n).obj X) where
  vertex := fun _ => 𝟙 _
  edge := fun _ => 𝟙 _
  source_comm := by
    intro i
    change 𝟙 _ ≫ 𝟙 _ = (B.map (𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _
    simp only [B.map_id, Category.id_comp]
  target_comm := by
    intro i
    change 𝟙 _ ≫ 𝟙 _ = (𝟙 _ ≫ B.map (𝟙 _)) ≫ 𝟙 _
    simp only [B.map_id, Category.id_comp]

/-- The all-degree forward square of the nerve/path equivalence is natural
in every semantic transport functor, including coefficient and context maps. -/
def changeNervePathsNaturalityIso (B : C ⥤ D) (n : ℕ) :
    changeNerveToPaths C n ⋙ changeNervePathsMap B n ≅
      changeNerveMap B n ⋙ changeNerveToPaths D n :=
  NatIso.ofComponents (fun X => asIso (changeNervePathsNaturalityHom B n X)) (by
    intro X Y f
    apply GeneralChangePathHom.ext
    · funext i
      apply Core.hom_ext
      change B.map (f.iso.app i).hom ≫ 𝟙 _ = 𝟙 _ ≫ B.map (f.iso.app i).hom
      simp only [Category.comp_id, Category.id_comp]
    · funext i
      apply Core.hom_ext
      apply Arrow.hom_ext
      · change B.map (f.iso.app i.castSucc).hom ≫ 𝟙 _ =
          𝟙 _ ≫ B.map (f.iso.app i.castSucc).hom
        simp only [Category.comp_id, Category.id_comp]
      · change B.map (f.iso.app i.succ).hom ≫ 𝟙 _ = 𝟙 _ ≫ B.map (f.iso.app i.succ).hom
        simp only [Category.comp_id, Category.id_comp])

/-- Read the identity component of forward naturality at any vertex. -/
@[simp] theorem changeNervePathsNaturalityHom_vertex (B : C ⥤ D) (n : ℕ)
    (X : ChangeNerveGroupoid C n) (i : Fin (n + 1)) :
    ((changeNervePathsNaturalityHom B n X).vertex i).iso.hom = 𝟙 (B.obj (X.of.obj i)) := rfl

/-- Read the source component of forward naturality at any edge. -/
@[simp] theorem changeNervePathsNaturalityHom_edge_left (B : C ⥤ D) (n : ℕ)
    (X : ChangeNerveGroupoid C n) (i : Fin n) :
    ((changeNervePathsNaturalityHom B n X).edge i).iso.hom.left =
      𝟙 (B.obj (X.of.obj i.castSucc)) := rfl

/-- Read the target component of forward naturality at any edge. -/
@[simp] theorem changeNervePathsNaturalityHom_edge_right (B : C ⥤ D) (n : ℕ)
    (X : ChangeNerveGroupoid C n) (i : Fin n) :
    ((changeNervePathsNaturalityHom B n X).edge i).iso.hom.right =
      𝟙 (B.obj (X.of.obj i.succ)) := rfl

/-- Diagram reconstruction commutes with semantic transport; adjacent-arrow
preservation supplies the natural comparison for every long composite. -/
def changePathsToNerveNaturalityDiagramIso (B : C ⥤ D) (n : ℕ)
    (x : ChangeNervePaths C n) :
    ((changePathsToNerve D n).obj ((changeNervePathsMap B n).obj x)).of ≅
      ((changeNerveMap B n).obj ((changePathsToNerve C n).obj x)).of :=
  ComposableArrows.isoMk (fun _ => Iso.refl _) (by
    intro k hk
    let i : Fin n := ⟨k, hk⟩
    change changeNerveEdge ((changePathsToNerve D n).obj ((changeNervePathsMap B n).obj x))
        i.castSucc i.succ _ ≫ 𝟙 _ =
      𝟙 _ ≫ B.map (changeNerveEdge ((changePathsToNerve C n).obj x) i.castSucc i.succ _)
    rw [Category.comp_id, Category.id_comp, changePathsToNerve_adjacent,
      changePathsToNerve_adjacent, changeNervePathsMap_adjacent])

/-- The inverse square of the nerve/path equivalence is natural on complete
diagrams and all vertexwise natural comparison isomorphisms. -/
def changePathsToNerveNaturalityIso (B : C ⥤ D) (n : ℕ) :
    changeNervePathsMap B n ⋙ changePathsToNerve D n ≅
      changePathsToNerve C n ⋙ changeNerveMap B n :=
  NatIso.ofComponents (fun x => Core.isoMk (changePathsToNerveNaturalityDiagramIso B n x)) (by
    intro x y f
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    change B.map (f.vertex i).iso.hom ≫ 𝟙 _ = 𝟙 _ ≫ B.map (f.vertex i).iso.hom
    simp only [Category.comp_id, Category.id_comp])

/-- Every vertex component of the inverse naturality square is the identity. -/
@[simp] theorem changePathsToNerveNaturalityIso_vertex (B : C ⥤ D) (n : ℕ)
    (x : ChangeNervePaths C n) (i : Fin (n + 1)) :
    (((changePathsToNerveNaturalityIso B n).hom.app x).iso.app i).hom =
      𝟙 (B.obj (x.vertex i).of) := rfl

/-- The long-edge evaluation square is the existing witnessed-path transport
theorem, specialized to the identity rule presentations without extra inputs. -/
theorem changeNervePathsMap_evaluate (B : C ⥤ D) (n : ℕ) :
    Nonempty (changeNervePathsMap B n ⋙ generalPathEvaluate (𝟭 (ChangeGroupoid D)) n ≅
      generalPathEvaluate (𝟭 (ChangeGroupoid C)) n ⋙ mapChanges B) := by
  exact generalPathMap_evaluate (𝟭 (ChangeGroupoid C)) (𝟭 (ChangeGroupoid D)) B
    (mapChanges B) (Iso.refl (mapChanges B)) n

end SHIGURE.SemanticChanges
