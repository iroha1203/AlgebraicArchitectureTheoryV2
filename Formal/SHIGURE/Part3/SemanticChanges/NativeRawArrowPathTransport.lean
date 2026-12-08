import Formal.SHIGURE.Part3.SemanticChanges.ChangeNervePathsReindex
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveWitnessTransport

/-! # Transport the original raw edges and all endpoint isomorphisms -/

universe u v w

noncomputable section

namespace SHIGURE.SemanticChanges.RawArrowPaths

open CategoryTheory SHIGURE.ConstrainedChanges

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
  {P Q : Type w} (source : P ≃ Arrow C) (target : Q ≃ Arrow D)

/-- The full primitive record and its actual change-groupoid object correspond exactly. -/
def coreObjects : P ≃ ChangeGroupoid C :=
  source.trans { toFun := Core.mk, invFun := Core.of, left_inv := fun _ => rfl, right_inv := fun _ => rfl }

/-- All comparisons of raw changes are actual comparisons of their whole fixed arrows. -/
abbrev Records := InducedCategory (ChangeGroupoid C) (coreObjects source)

/-- Both directions retain the exact edge record, including its original independent endpoints. -/
def changeEquivalence : Records source ≌ ChangeGroupoid C :=
  Equivalence.induced (coreObjects source)

/-- Original primitive edges with both specified endpoint identifications. -/
abbrev Paths (n : ℕ) := GeneralChangePath (changeEquivalence source).functor n

/-- Interpret whole raw paths in the native nerve, at every degree. -/
def pathEquivalence (n : ℕ) : Paths source n ≌ ChangeNerveGroupoid C n :=
  (changePathsReindex (changeEquivalence source).functor n).asEquivalence.trans
    (changeNervePathsEquivalence C n).symm

/-- The evaluation reconstructs the actual original edge with both endpoint maps. -/
theorem pathEquivalence_functor (n : ℕ) :
    (pathEquivalence source n).functor = generalPathToChangeNerve C (changeEquivalence source).functor n :=
  changePathsReindex_toNerve _ n

/-- Recover the exact original primitive record of each whole transported arrow. -/
def mapRecords (L : C ⥤ D) : Records source ⥤ Records target :=
  ((changeEquivalence source).functor ⋙ mapChanges L) ⋙ (changeEquivalence target).inverse

/-- The semantic readout of a record uses the given whole transport on all its comparisons. -/
def mapRecords_evaluation (L : C ⥤ D) :
    mapRecords source target L ⋙ (changeEquivalence target).functor ≅
      (changeEquivalence source).functor ⋙ mapChanges L :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (changeEquivalence target).counitIso ≪≫ Functor.rightUnitor _

/-- Apply an actual whole functor at every vertex, original edge, and selected glue isomorphism. -/
def map (L : C ⥤ D) (n : ℕ) : Paths source n ⥤ Paths target n :=
  generalPathMap (changeEquivalence source).functor (changeEquivalence target).functor L
    (mapRecords source target L) (mapRecords_evaluation source target L) n

/-- The whole evaluated transport agrees with the actual nerve at every degree and on every comparison. -/
def map_evaluation (L : C ⥤ D) (n : ℕ) :
    map source target L n ⋙ (pathEquivalence target n).functor ≅
      (pathEquivalence source n).functor ⋙ changeNerveMap L n := by
  rw [pathEquivalence_functor, pathEquivalence_functor]
  exact generalPathToChangeNerveNaturality (changeEquivalence source).functor
    (changeEquivalence target).functor L (mapRecords source target L)
    (mapRecords_evaluation source target L) n

/-- Each source glue θ is its original whole image composed with the exact raw edge comparison. -/
theorem map_sourceIso (L : C ⥤ D) {n : ℕ} (X : Paths source n) (i : Fin n) :
    (((map source target L n).obj X).sourceIso i).hom =
      L.map (X.sourceIso i).hom ≫
        ((mapRecords_evaluation source target L).inv.app (X.edge i)).iso.hom.left := rfl

/-- Each target glue θ is the same original whole image, with the forward edge comparison. -/
theorem map_targetIso (L : C ⥤ D) {n : ℕ} (X : Paths source n) (i : Fin n) :
    (((map source target L n).obj X).targetIso i).hom =
      ((mapRecords_evaluation source target L).hom.app (X.edge i)).iso.hom.right ≫
        L.map (X.targetIso i).hom := rfl

/-- Both original identifications contribute to the actual image of the adjacent state arrow. -/
theorem map_adjacent (L : C ⥤ D) {n : ℕ} (X : Paths source n) (i : Fin n) :
    ((map source target L n).obj X).adjacent i = L.map (X.adjacent i) :=
  generalPathMap_adjacent (changeEquivalence source).functor (changeEquivalence target).functor L
    (mapRecords source target L) (mapRecords_evaluation source target L) X i


section Pasting

variable {A B M N : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} M] [Category.{v} N]
  {P₀ P₁ P₂ P₃ : Type w}
  (a : P₀ ≃ Arrow A) (b : P₁ ≃ Arrow B) (c : P₂ ≃ Arrow M) (d : P₃ ≃ Arrow N)

/-- Transport two actual raw steps and read the adjacent arrow, including both original endpoint maps. -/
theorem map_comp_adjacent (F : A ⥤ B) (G : B ⥤ N) {n : ℕ} (X : Paths a n) (i : Fin n) :
    (((map a b F n ⋙ map b d G n).obj X).adjacent i) = (F ⋙ G).map (X.adjacent i) :=
  (map_adjacent b d G ((map a b F n).obj X) i).trans
    (congrArg (fun f => G.map f) (map_adjacent a b F X i))

/-- The genuine mixed comparison commutes with both actual raw adjacent images. -/
theorem mixed_adjacent (F : A ⥤ B) (G : B ⥤ N) (H : A ⥤ M) (K : M ⥤ N)
    (χ : F ⋙ G ≅ H ⋙ K) {n : ℕ} (X : Paths a n) (i : Fin n) :
    ((map a b F n ⋙ map b d G n).obj X).adjacent i ≫ χ.hom.app (X.vertex i.succ).of =
      χ.hom.app (X.vertex i.castSucc).of ≫ ((map a c H n ⋙ map c d K n).obj X).adjacent i := by
  rw [map_comp_adjacent a b d F G X i, map_comp_adjacent a c d H K X i]
  exact χ.hom.naturality (X.adjacent i)

end Pasting

end SHIGURE.SemanticChanges.RawArrowPaths
