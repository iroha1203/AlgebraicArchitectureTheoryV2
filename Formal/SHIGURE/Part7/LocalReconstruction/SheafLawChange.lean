import Formal.SHIGURE.Part7.LocalReconstruction.CopyingRestriction

/-! # Changing coefficients with local Law tests on all test schemes

## Implementation notes

Use the whole relative Zariski site. The same Law test applies to the
original and restricted diagrams because their satisfying assignments
coincide on each test over the new base. Restrict the two functors to
the full subcategories and compare their arrows through the inclusions.
There is no local splitting hypothesis in this construction.
-/

namespace SHIGURE.Reconstruction.SheafTables

open CategoryTheory AlgebraicGeometry Opposite SHIGURE.Copying

universe u v w

noncomputable section

/-- Two functors to a full subcategory agree as soon as the underlying functors do. -/
theorem into_full {C : Type v} [Category* C] {D : Type w} [Category* D] (P : ObjectProperty D)
    {F G : C ⥤ P.FullSubcategory} (h : F ⋙ P.ι = G ⋙ P.ι) : F = G := by
  have aux {A B : C ⥤ D} (e : A = B) (a : ∀ X, P (A.obj X)) (b : ∀ X, P (B.obj X)) :
      P.lift A a = P.lift B b := by
    subst B
    rfl
  exact aux h (fun X => (F.obj X).property) (fun X => (G.obj X).property)

namespace LawModels

variable (T : Theory.{u}) {X Y Z : Scheme.{u}}

/-- Local diagrams satisfying the specified Laws on all scheme tests. -/
abbrev Tables (X : Scheme.{u}) :=
  (Diagram.laws T (Scheme.zariskiTopology.over X)).FullSubcategory

/-- The full semantic category of Definition 4.1 at a fixed base scheme. -/
abbrev Structures (X : Scheme.{u}) :=
  (Diagram.semanticLaws T (Scheme.zariskiTopology.over X)).FullSubcategory

/-- Reading of sheaf structures with all the Law implications. -/
def reading (X : Scheme.{u}) : Structures T X ⥤ Tables T X :=
  (Diagram.modelIso T _).hom.toFunctor

/-- Assembly of sheaf diagrams satisfying the Law tests. -/
def assembly (X : Scheme.{u}) : Tables T X ⥤ Structures T X :=
  (Diagram.modelIso T _).inv.toFunctor

/-- Reading does not alter the graphs of the underlying structures. -/
theorem reading_forget (X : Scheme.{u}) :
    reading T X ⋙ (Diagram.laws T _).ι = (Diagram.semanticLaws T _).ι ⋙ Diagram.reading T.signature _ :=
  CopyingTables.reading_forget _ _ (Diagram.laws_iff T)

/-- All arrows have their original assembly under the forgetful functor. -/
theorem assembly_forget (X : Scheme.{u}) :
    assembly T X ⋙ (Diagram.semanticLaws T _).ι = (Diagram.laws T _).ι ⋙ Diagram.assembly T.signature _ :=
  rfl

/-- The semantic change of coefficients uses the local interpretation of
each formula over the composite test scheme. -/
def change (f : Y ⟶ X) : Structures T X ⥤ Structures T Y :=
  (Diagram.semanticLaws T _).lift
    ((Diagram.semanticLaws T _).ι ⋙ restrictStructureFunctor T.signature f)
    (fun M n => restrictStructure_holdsLaw f M.obj (T.law n) (M.property n))

/-- On primitive data this is the original change from Chapter 4. -/
theorem change_forget (f : Y ⟶ X) :
    change T f ⋙ (Diagram.semanticLaws T _).ι =
      (Diagram.semanticLaws T _).ι ⋙ restrictStructureFunctor T.signature f := rfl

/-- Identity coefficient change of the actual Law models. -/
theorem change_id (X : Scheme.{u}) : change T (𝟙 X) = 𝟭 _ := by
  apply into_full (Diagram.semanticLaws T _)
  rw [change_forget, restrictStructureFunctor_id]
  rfl

/-- The composite acts by restriction along the composite scheme map. -/
theorem change_comp (f : Y ⟶ X) (g : Z ⟶ Y) :
    change T f ⋙ change T g = change T (g ≫ f) := by
  apply into_full (Diagram.semanticLaws T _)
  rw [Functor.assoc, change_forget, ← Functor.assoc, change_forget, Functor.assoc,
    restrictStructureFunctor_comp, change_forget]

/-- Pullback of a diagram retains every Law on the reindexed tests. -/
theorem laws_pull (f : Y ⟶ X) (A : Tables T X) :
    Diagram.laws T _ ((Diagram.pull T.signature f).obj A.obj) := by
  apply (Diagram.laws_iff T _).mpr
  change Diagram.semanticLaws T _ ((Diagram.pull T.signature f ⋙ Diagram.assembly _ _).obj A.obj)
  rw [Diagram.pull_assembly]
  exact ((change T f).obj ((assembly T X).obj A)).property

/-- Restrict each table and comparison, carrying the derived Law proof. -/
def pull (f : Y ⟶ X) : Tables T X ⥤ Tables T Y :=
  (Diagram.laws T _).lift ((Diagram.laws T _).ι ⋙ Diagram.pull T.signature f) (laws_pull T f)

/-- The table change is the primitive change on all objects and maps. -/
theorem pull_forget (f : Y ⟶ X) :
    pull T f ⋙ (Diagram.laws T _).ι = (Diagram.laws T _).ι ⋙ Diagram.pull T.signature f := rfl

/-- The unit is computed by the original reindexing on all tests. -/
theorem pull_id (X : Scheme.{u}) : pull T (𝟙 X) = 𝟭 _ := by
  apply into_full (Diagram.laws T _)
  rw [pull_forget, Diagram.pull_id]
  rfl

/-- Two changes on Law tables agree with the single composite change. -/
theorem pull_comp (f : Y ⟶ X) (g : Z ⟶ Y) : pull T f ⋙ pull T g = pull T (g ≫ f) := by
  apply into_full (Diagram.laws T _)
  rw [Functor.assoc, pull_forget, ← Functor.assoc, pull_forget, Functor.assoc,
    Diagram.pull_comp, pull_forget]

/-- The reading square of Theorem 22.2a for the full Law subcategories. -/
theorem reading_pull (f : Y ⟶ X) :
    reading T X ⋙ pull T f = change T f ⋙ reading T Y := by
  apply into_full (Diagram.laws T _)
  rw [Functor.assoc, pull_forget, ← Functor.assoc, reading_forget, Functor.assoc,
    Diagram.reading_pull, Functor.assoc (change T f), reading_forget,
    ← Functor.assoc (change T f), change_forget, Functor.assoc]

/-- Assembly commutes with the same change on the entire category. -/
theorem pull_assembly (f : Y ⟶ X) :
    pull T f ⋙ assembly T Y = assembly T X ⋙ change T f := by
  apply into_full (Diagram.semanticLaws T _)
  rw [Functor.assoc, assembly_forget, ← Functor.assoc, pull_forget, Functor.assoc,
    Diagram.pull_assembly, Functor.assoc (assembly T X), change_forget,
    ← Functor.assoc (assembly T X), assembly_forget, Functor.assoc]

end LawModels
end
end SHIGURE.Reconstruction.SheafTables
