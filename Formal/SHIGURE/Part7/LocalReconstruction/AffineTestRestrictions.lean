import Formal.SHIGURE.Part7.LocalReconstruction.AffineCopyingChange
import Formal.SHIGURE.Part7.LocalReconstruction.SheafLawRestriction

/-! # Coefficients and selected declarations on algebra tests (Theorem 22.2a)

## Implementation notes

The original context inclusion supplies the arity transports and the
reindexing of Laws. Reading on all algebra tests is an equivalence. Thus
on these tables the restriction of declarations uses a quasi-inverse and
has natural comparison isomorphisms. Coefficient change itself is strict
and reindexes the given tables directly. The coefficient square uses
the unit and counit of the same equivalences on the two selected theories.
-/

namespace SHIGURE.Reconstruction.AffineTests

open CategoryTheory AlgebraicGeometry SHIGURE.Copying SheafTables DeclarationContext.Selected

universe u v w

noncomputable section

section Equivalences

variable {A B C D X Y Z W : Type v} [Category.{w} A] [Category.{w} B] [Category.{w} C] [Category.{w} D]
  [Category.{w} X] [Category.{w} Y] [Category.{w} Z] [Category.{w} W]

/-- The reading square induces the corresponding assembly square. -/
def assemblySquare (e : A ≌ X) (d : B ≌ Y) (F : A ⥤ B) (H : X ⥤ Y)
    (h : e.functor ⋙ H = F ⋙ d.functor) : H ⋙ d.inverse ≅ e.inverse ⋙ F :=
  Functor.isoWhiskerRight e.counitIso.symm (H ⋙ d.inverse) ≪≫
    Functor.isoWhiskerLeft e.inverse (Functor.isoWhiskerRight (eqToIso h) d.inverse) ≪≫
    Functor.isoWhiskerLeft (e.inverse ⋙ F) d.unitIso.symm

/-- The original comparison of the two restriction orders on the four
semantic categories gives a comparison on their four table categories. -/
def restrictionSquare (e : A ≌ X) (d : B ≌ Y) (a : C ≌ Z) (b : D ≌ W)
    (F : A ⥤ B) (G : C ⥤ D) (H : X ⥤ Y) (K : Z ⥤ W)
    (h : e.functor ⋙ H = F ⋙ d.functor) (k : a.functor ⋙ K = G ⋙ b.functor)
    {U : A ⥤ C} {V : B ⥤ D} (α : U ⋙ G ≅ F ⋙ V) :
    (e.inverse ⋙ U ⋙ a.functor) ⋙ K ≅ H ⋙ d.inverse ⋙ V ⋙ b.functor :=
  Functor.isoWhiskerLeft (e.inverse ⋙ U) (eqToIso k) ≪≫
    Functor.isoWhiskerLeft e.inverse (Functor.isoWhiskerRight α b.functor) ≪≫
    Functor.isoWhiskerRight (assemblySquare e d F H h).symm (V ⋙ b.functor)

end Equivalences

variable (T : Theory.{u}) {R S D : CommRingCat.{u}}

/-- Algebra models with just the written Law conditions. -/
abbrev LawTables (R : CommRingCat.{u}) := (Diagram.laws T (topology R)).FullSubcategory

/-- All sheaf models of the same Laws on relative schemes. -/
abbrev LawStructures (R : CommRingCat.{u}) := (Diagram.semanticLaws T (relative R)).FullSubcategory

/-- Restriction of the actual sheaf models satisfying all the Laws. -/
def changeLaws (g : R ⟶ S) : LawStructures T R ⥤ LawStructures T S :=
  LawModels.change T (Spec.map g)

/-- The original coefficient functor on the underlying primitive structures. -/
theorem changeLaws_forget (g : R ⟶ S) :
    changeLaws T g ⋙ (Diagram.semanticLaws T (relative S)).ι =
      (Diagram.semanticLaws T (relative R)).ι ⋙ restrictStructureFunctor T.signature (Spec.map g) :=
  LawModels.change_forget T (Spec.map g)

/-- The unit comparison on the relative Law models. -/
theorem changeLaws_id (R : CommRingCat.{u}) : changeLaws T (𝟙 R) = 𝟭 _ := by
  rw [changeLaws, Spec.map_id, LawModels.change_id]

/-- Composition on the relative Law models is inherited from the test schemes. -/
theorem changeLaws_comp (f : R ⟶ S) (g : S ⟶ D) :
    changeLaws T f ⋙ changeLaws T g = changeLaws T (f ≫ g) := by
  rw [changeLaws, changeLaws, changeLaws, Spec.map_comp, LawModels.change_comp]

/-- Reindex every test and retain the given local Law implications. -/
def pullLaws (g : R ⟶ S) : LawTables T R ⥤ LawTables T S :=
  (Diagram.laws T (topology S)).lift ((Diagram.laws T (topology R)).ι ⋙ pull T.signature g)
    (fun A n U x hx => (pull_formula g A.obj (T.law n).conclusion U.unop x).mpr
      (A.property n _ x ((pull_formula g A.obj (T.law n).input U.unop x).mp hx)))

/-- Law models use the same graphs at every test. -/
theorem pullLaws_forget (g : R ⟶ S) :
    pullLaws T g ⋙ (Diagram.laws T (topology S)).ι =
      (Diagram.laws T (topology R)).ι ⋙ pull T.signature g := rfl

/-- Strict unit comparison on the local Law subcategory. -/
theorem pullLaws_id (R : CommRingCat.{u}) : pullLaws T (𝟙 R) = 𝟭 _ := by
  apply into_full (Diagram.laws T (topology R))
  rw [pullLaws_forget, pull_id]
  rfl

/-- Composition agreement on every local Law model and comparison. -/
theorem pullLaws_comp (f : R ⟶ S) (g : S ⟶ D) :
    pullLaws T f ⋙ pullLaws T g = pullLaws T (f ≫ g) := by
  apply into_full (Diagram.laws T (topology D))
  rw [Functor.assoc, pullLaws_forget, ← Functor.assoc, pullLaws_forget,
    Functor.assoc, pull_comp, pullLaws_forget]

/-- Restricting to Law models leaves the whole reading functor unchanged. -/
theorem law_reading (R : CommRingCat.{u}) :
    (modelEquivalence R T).functor ⋙ (Diagram.laws T (topology R)).ι =
      (Diagram.semanticLaws T (relative R)).ι ⋙ readTests T.signature R := by
  let F := DenseTests.restricted (spectrum R) (topology R) (relative R)
    (Diagram.semanticLaws T (relative R)) (Diagram.semanticLaws T (topology R))
    (fun M => forall_congr' fun n => DenseTests.holds_iff _ _ _ M (T.law n))
  change (F ⋙ (Diagram.modelIso T (topology R)).hom.toFunctor) ⋙ (Diagram.laws T (topology R)).ι = _
  exact congrArg (fun G => F ⋙ G)
    (CopyingTables.reading_forget _ _ (Diagram.laws_iff T (J := topology R)))

/-- The algebra reading of all sheaf models agrees with both coefficient changes. -/
theorem law_reading_pull (g : R ⟶ S) :
    (modelEquivalence R T).functor ⋙ pullLaws T g =
      changeLaws T g ⋙ (modelEquivalence S T).functor := by
  apply into_full (Diagram.laws T (topology S))
  rw [Functor.assoc, pullLaws_forget, ← Functor.assoc, law_reading,
    Functor.assoc, reading_pull, Functor.assoc (changeLaws T g), law_reading]
  rfl

/-- Assembly commutes with changing coefficients on Law models. -/
def pullLaws_assembly (g : R ⟶ S) :
    pullLaws T g ⋙ (modelEquivalence S T).inverse ≅
      (modelEquivalence R T).inverse ⋙ changeLaws T g :=
  assemblySquare (modelEquivalence R T) (modelEquivalence S T)
    (changeLaws T g) (pullLaws T g) (law_reading_pull T g)

/-- Assembly commutes with changing coefficients on locally split copying models. -/
def pullCopying_assembly (g : R ⟶ S) :
    pullCopying T g ⋙ (copyingEquivalence S T).inverse ≅
      (copyingEquivalence R T).inverse ⋙ restrictCopyingCoefficients T (Spec.map g) :=
  assemblySquare (copyingEquivalence R T) (copyingEquivalence S T)
    (restrictCopyingCoefficients T (Spec.map g)) (pullCopying T g) (copying_reading_pull T g)

variable {P : PrimitivePresentation.{u}} {V U : DeclarationContext P} (inside : V ≤ U)

/-- Keep the selected declarations, using their actual inclusion of names
and the retyped Laws on the smaller context. -/
def lawRestriction (R : CommRingCat.{u}) :
    LawStructures (theory U) R ⥤ LawStructures (theory V) R :=
  LawModels.restriction (namesOfLE inside) (LawModels.selected_laws inside) (Spec R)

/-- The coefficient and declaration restrictions on relative sheaf models commute. -/
def lawRestrictionChange (g : R ⟶ S) :
    lawRestriction inside R ⋙ changeLaws (theory V) g ≅
      changeLaws (theory U) g ⋙ lawRestriction inside S :=
  LawModels.restrictionChange (S := theory V) (T := theory U)
    (namesOfLE inside) (LawModels.selected_laws inside) (Spec.map g)

/-- Retype the local Law models on the selected names. -/
def reduct (R : CommRingCat.{u}) : LawTables (theory U) R ⥤ LawTables (theory V) R :=
  (modelEquivalence R _).inverse ⋙ lawRestriction inside R ⋙ (modelEquivalence R _).functor

/-- Reading and restriction agree at every Law model. -/
def reading_reduct (R : CommRingCat.{u}) :
    (modelEquivalence R _).functor ⋙ reduct inside R ≅
      lawRestriction inside R ⋙ (modelEquivalence R _).functor :=
  Functor.isoWhiskerRight (modelEquivalence R _).unitIso.symm
    (lawRestriction inside R ⋙ (modelEquivalence R _).functor)

/-- Assembly and declaration restriction agree on the local Law tables. -/
def reduct_assembly (R : CommRingCat.{u}) :
    reduct inside R ⋙ (modelEquivalence R _).inverse ≅
      (modelEquivalence R _).inverse ⋙ lawRestriction inside R :=
  Functor.isoWhiskerLeft ((modelEquivalence R _).inverse ⋙ lawRestriction inside R)
    (modelEquivalence R _).unitIso.symm

/-- The comparison between coefficient and declaration restrictions on all Law tables. -/
def reductChange (g : R ⟶ S) :
    reduct inside R ⋙ pullLaws (theory V) g ≅ pullLaws (theory U) g ⋙ reduct inside S :=
  restrictionSquare (modelEquivalence R (theory U)) (modelEquivalence S (theory U))
    (modelEquivalence R (theory V)) (modelEquivalence S (theory V))
    _ _ _ _ (law_reading_pull (theory U) g)
    (law_reading_pull (theory V) g) (lawRestrictionChange inside g)

/-- Retype the copying tables by restricting the whole locally split structure. -/
def copyingReduct (R : CommRingCat.{u}) : CopyingModels R (theory U) ⥤ CopyingModels R (theory V) :=
  (copyingEquivalence R _).inverse ⋙ restrictCopyingPresentation inside (Spec R) ⋙
    (copyingEquivalence R _).functor

/-- Reading and declaration restriction agree for all locally split models. -/
def copying_reading_reduct (R : CommRingCat.{u}) :
    (copyingEquivalence R _).functor ⋙ copyingReduct inside R ≅
      restrictCopyingPresentation inside (Spec R) ⋙ (copyingEquivalence R _).functor :=
  Functor.isoWhiskerRight (copyingEquivalence R _).unitIso.symm
    (restrictCopyingPresentation inside (Spec R) ⋙ (copyingEquivalence R _).functor)

/-- The inverse equivalence commutes with restricting copying declarations. -/
def copyingReduct_assembly (R : CommRingCat.{u}) :
    copyingReduct inside R ⋙ (copyingEquivalence R _).inverse ≅
      (copyingEquivalence R _).inverse ⋙ restrictCopyingPresentation inside (Spec R) :=
  Functor.isoWhiskerLeft ((copyingEquivalence R _).inverse ⋙ restrictCopyingPresentation inside (Spec R))
    (copyingEquivalence R _).unitIso.symm

/-- The same coefficient comparison commutes with the selected copying declarations. -/
def copyingReductChange (g : R ⟶ S) :
    copyingReduct inside R ⋙ pullCopying (theory V) g ≅
      pullCopying (theory U) g ⋙ copyingReduct inside S :=
  restrictionSquare (copyingEquivalence R (theory U)) (copyingEquivalence S (theory U))
    (copyingEquivalence R (theory V)) (copyingEquivalence S (theory V))
    _ _ _ _ (copying_reading_pull (theory U) g)
    (copying_reading_pull (theory V) g) (restrictCopyingPresentation_changeIso inside (Spec.map g))

end

end SHIGURE.Reconstruction.AffineTests
