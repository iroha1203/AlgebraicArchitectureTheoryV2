import Formal.SHIGURE.Part3.SemanticChanges.TheorySemanticsAssembly

/-! # Reusing native coefficient rows along a theory functor

Reindexing keeps each native coefficient pseudofunctor and each actual
pullback. Its unit, composition and interchange cells are the existing cells
evaluated at the image theory or interpretation.
-/

open CategoryTheory

universe bu bv iu iv ju jv cu cv

namespace SHIGURE.SemanticChanges.TheoryRows

variable {B : Type bu} {I : Type iu} {J : Type ju}
variable [Category.{bv} B] [Category.{iv} I] [Category.{jv} J]
variable (D : TheoryRows.{bu,bv,iu,iv,cu,cv} B I) (G : J ⥤ I)

/-- Reuse the native rows at the theories and arrows selected by an ordinary functor. -/
def reindex : TheoryRows.{bu,bv,ju,jv,cu,cv} B J where
  coeff X := D.coeff (G.obj X)
  pull R {X Y} i := D.pull R (G.map i)
  pull_id R X := by simpa only [G.map_id] using D.pull_id R (G.obj X)
  pull_comp R {X Y Z} i k := by
    simpa only [G.map_comp] using D.pull_comp R (G.map i) (G.map k)
  square {R S} f {X Y} i := D.square f (G.map i)

/-- Reindexing retains the actual coefficient pseudofunctor, without rebuilding it. -/
@[simp] theorem reindex_coeff (X : J) : (D.reindex G).coeff X = D.coeff (G.obj X) := rfl

/-- Reindexing retains the actual native pullback at the mapped interpretation. -/
@[simp] theorem reindex_pull (R : B) {X Y : J} (i : X ⟶ Y) :
    (D.reindex G).pull R i = D.pull R (G.map i) := rfl

/-- Existing coefficient-unit naturality supplies the reindexed modification condition. -/
theorem reindex_unitNatural (unit : ∀ R, D.UnitNatural R) (R : B) :
    (D.reindex G).UnitNatural R := by
  intro X Y i
  exact unit R (G.map i)

/-- Existing coefficient-composition naturality supplies the reindexed condition. -/
theorem reindex_compNatural
    (comp : ∀ {R S T : B} (f : R ⟶ S) (g : S ⟶ T), D.CompNatural f g)
    {R S T : B} (f : R ⟶ S) (g : S ⟶ T) :
    (D.reindex G).CompNatural f g := by
  intro X Y i
  exact comp f g (G.map i)

/-- The reindexed interchange is exactly the native equality-induced cell. -/
theorem reindex_interchange {R S : B} (f : R ⟶ S) {X Y : J} (i : X ⟶ Y) :
    ((D.reindex G).change f).naturality i.toLoc =
      (D.change f).naturality (G.map i).toLoc := rfl

/-- Assemble the existing rows and their native coherent cells after reindexing. -/
def reindexFamily (unit : ∀ R, D.UnitNatural R)
    (comp : ∀ {R S T : B} (f : R ⟶ S) (g : S ⟶ T), D.CompNatural f g) :=
  (D.reindex G).assemble (D.reindex_unitNatural G unit) (D.reindex_compNatural G comp)

end SHIGURE.SemanticChanges.TheoryRows

universe fu fv gu gv

namespace SHIGURE.SemanticChanges

/-- The existing copy-object functor reads an explicitly supplied arrow representative. -/
private theorem pointwiseCopy_map {C : Type fu} [Category.{fv} C]
    {E : Type gu} [Category.{gv} E] (F : C ⥤ E) (obj : C → E)
    (map : ∀ {X Y : C}, (X ⟶ Y) → (obj X ⟶ obj Y))
    (objects : ∀ X, F.obj X = obj X)
    (arrows : ∀ {X Y : C} (f : X ⟶ Y), HEq (F.map f) (map f)) {X Y : C} (f : X ⟶ Y) :
    (F.copyObj obj (fun X => eqToIso (objects X))).map f = map f := by
  change eqToHom (objects X).symm ≫ F.map f ≫ eqToHom (objects Y) = map f
  exact ((conj_eqToHom_iff_heq (map f) (F.map f)
    (objects X).symm (objects Y).symm).2 (arrows f).symm).symm

/-- Keep specified object and arrow representatives while transporting an existing functor's laws.
The data constructor is immediate: the original functor occurs only in proofs of the two laws. -/
def functorOfPointwiseHEq {C : Type fu} [Category.{fv} C]
    {E : Type gu} [Category.{gv} E] (F : C ⥤ E) (obj : C → E)
    (map : ∀ {X Y : C}, (X ⟶ Y) → (obj X ⟶ obj Y))
    (objects : ∀ X, F.obj X = obj X)
    (arrows : ∀ {X Y : C} (f : X ⟶ Y), HEq (F.map f) (map f)) : C ⥤ E where
  obj := obj
  map := map
  map_id X := by
    rw [← pointwiseCopy_map F obj map objects arrows (𝟙 X)]
    exact (F.copyObj obj (fun X => eqToIso (objects X))).map_id X
  map_comp f g := by
    rw [← pointwiseCopy_map F obj map objects arrows (f ≫ g),
      ← pointwiseCopy_map F obj map objects arrows f,
      ← pointwiseCopy_map F obj map objects arrows g]
    exact (F.copyObj obj (fun X => eqToIso (objects X))).map_comp f g

end SHIGURE.SemanticChanges
