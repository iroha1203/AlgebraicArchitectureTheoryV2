import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafLocallyFree
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafCoherence
import Mathlib.CategoryTheory.Pi.Basic

/-! # Section tables indexed by an arbitrary set of sorts (Theorem 22.2a)

## Implementation notes

Products of categories allow arbitrary and even empty sets of sorts.
Full subcategories at individual sorts impose quasi-coherence, finite
local freeness, or the rank at that sort. Reindexing is literal evaluation
along a map of sorts, and commutes with both functors, pullback and the
written rank conditions. No finite or common trivializing cover is required.
-/

noncomputable section

universe u v w z t

namespace SHIGURE.Reconstruction.ModuleSheaf

open AlgebraicGeometry CategoryTheory SchemeDescent

section Products

variable {I : Type v} {C D : I → Type w}
  [∀ i, Category.{z} (C i)] [∀ i, Category.{z} (D i)]

/-- The prescribed isomorphisms at each sort induce an isomorphism on
families and all families of maps. -/
private def productIso (e : ∀ i, Cat.of (C i) ≅ Cat.of (D i)) :
    Cat.of (∀ i, C i) ≅ Cat.of (∀ i, D i) where
  hom := (Functor.pi (C := C) (D := D) fun i => (e i).hom.toFunctor).toCatHom
  inv := (Functor.pi (C := D) (D := C) fun i => (e i).inv.toFunctor).toCatHom
  hom_inv_id := Cat.ext (Functor.pi_ext _ _ fun i =>
    congrArg (fun F : C i ⥤ C i => Pi.eval C i ⋙ F)
      (congrArg Cat.Hom.toFunctor (e i).hom_inv_id))
  inv_hom_id := Cat.ext (Functor.pi_ext _ _ fun i =>
    congrArg (fun F : D i ⥤ D i => Pi.eval D i ⋙ F)
      (congrArg Cat.Hom.toFunctor (e i).inv_hom_id))

end Products

variable (I : Type v) (X : Scheme.{u})

/-- Isomorphism of categories for arbitrary sort families of module sheaves. -/
def familyIso : Cat.of (I → X.Modules) ≅ Cat.of (I → Table X) :=
  productIso (C := fun _ : I => X.Modules) (D := fun _ => Table X) fun _ => categoryIso X

/-- The analogous isomorphism for quasi-coherent carriers at every sort. -/
def quasiFamilyIso :
    Cat.of (I → (quasiModules X).FullSubcategory) ≅
      Cat.of (I → (quasiTables X).FullSubcategory) :=
  productIso (C := fun _ : I => (quasiModules X).FullSubcategory)
    (D := fun _ => (quasiTables X).FullSubcategory) fun _ => quasiIso X

/-- Variable-rank families of finite locally free carriers. -/
def locallyFreeFamilyIso :
    Cat.of (I → ObjectProperty.FullSubcategory (IsFiniteLocallyFreeModule (X := X))) ≅
      Cat.of (I → ObjectProperty.FullSubcategory (LocallyFree (X := X))) :=
  productIso (C := fun _ : I => ObjectProperty.FullSubcategory (IsFiniteLocallyFreeModule (X := X)))
    (D := fun _ => ObjectProperty.FullSubcategory (LocallyFree (X := X))) fun _ => locallyFreeIso X

/-- A rank declaration can vary freely with the sort. -/
def rankFamilyIso (n : I → ℕ) :
    Cat.of (∀ i, ObjectProperty.FullSubcategory
        (fun M : X.Modules => IsFiniteLocallyFreeOfRank M (n i))) ≅
      Cat.of (∀ i, ObjectProperty.FullSubcategory (Rank (X := X) (n i))) :=
  productIso (C := fun i => ObjectProperty.FullSubcategory
    (fun M : X.Modules => IsFiniteLocallyFreeOfRank M (n i)))
    (D := fun i => ObjectProperty.FullSubcategory (Rank (X := X) (n i))) fun i => rankIso X (n i)

/-- Restricting a declaration to any support reindexes the same section
and restriction graphs. -/
theorem reindex_reading {J : Type t} (φ : J → I) :
    Pi.comap (fun _ : I => X.Modules) φ ⋙ (familyIso J X).hom.toFunctor =
      (familyIso I X).hom.toFunctor ⋙ Pi.comap (fun _ : I => Table X) φ := rfl

/-- Assembly commutes with arbitrary reindexing, on all comparisons too. -/
theorem reindex_assembly {J : Type t} (φ : J → I) :
    Pi.comap (fun _ : I => Table X) φ ⋙ (familyIso J X).inv.toFunctor =
      (familyIso I X).inv.toFunctor ⋙ Pi.comap (fun _ : I => X.Modules) φ := rfl

/-- Restriction along a map of sorts preserves the imposed ranks on both
the semantic and the table sides. -/
theorem reindex_rank {J : Type t} (φ : J → I) (n : I → ℕ) :
    Pi.comap (fun i => ObjectProperty.FullSubcategory
        (fun M : X.Modules => IsFiniteLocallyFreeOfRank M (n i))) φ ⋙
          (rankFamilyIso J X (n ∘ φ)).hom.toFunctor =
      (rankFamilyIso I X n).hom.toFunctor ⋙ Pi.comap (fun i =>
        ObjectProperty.FullSubcategory (Rank (X := X) (n i))) φ := rfl

variable {X} {Y Z W : Scheme.{u}}

/-- Pull back every carrier and every comparison. -/
def familyPullback (f : Y ⟶ X) : (I → Table X) ⥤ (I → Table Y) :=
  Functor.pi (C := fun _ => Table X) (D := fun _ => Table Y) fun _ => pullback f

/-- The comparison with the actual module pullback is a natural
isomorphism on families, even for an infinite support. -/
def familyComparison (f : Y ⟶ X) :
    familyPullback I f ⋙ (familyIso I Y).inv.toFunctor ≅
      (familyIso I X).inv.toFunctor ⋙
        Functor.pi (C := fun _ : I => X.Modules) (D := fun _ => Y.Modules)
          (fun _ => Scheme.Modules.pullback f) :=
  NatIso.pi (C := fun _ : I => Table X) (D := fun _ => Y.Modules)
    (fun _ => comparisonIso f)

/-- Changing coefficients does not disturb the restriction to a support. -/
theorem reindex_pullback {J : Type t} (φ : J → I) (f : Y ⟶ X) :
    Pi.comap (fun _ : I => Table X) φ ⋙ familyPullback J f =
      familyPullback I f ⋙ Pi.comap (fun _ : I => Table Y) φ := rfl

/-- Prescribed ranks are retained at every sort. -/
theorem familyRank_pullback (f : Y ⟶ X) (n : I → ℕ) (A : I → Table X)
    (h : ∀ i, Rank (n i) (A i)) :
    ∀ i, Rank (n i) ((familyPullback I f).obj A i) := fun i => (h i).pullback f

/-- The identity comparison on sort families. -/
def familyUnit (X : Scheme.{u}) : familyPullback I (𝟙 X) ≅ 𝟭 (I → Table X) :=
  NatIso.pi (C := fun _ : I => Table X) (D := fun _ => Table X) (fun _ => unitIso X)

/-- The composition comparison on sort families. -/
def familyComp (f : Z ⟶ Y) (g : Y ⟶ X) :
    familyPullback I g ⋙ familyPullback I f ≅ familyPullback I (f ≫ g) :=
  NatIso.pi (C := fun _ : I => Table X) (D := fun _ => Table Z) (fun _ => compositeIso f g)

/-- Transport along equality of scheme maps acts at every sort. -/
def familyTransport {f g : Y ⟶ X} (h : f = g) (A : I → Table X) :
    (familyPullback I f).obj A ≅ (familyPullback I g).obj A :=
  Pi.isoMk (C := fun _ : I => Table Y) (fun i => transport h (A i))

/-- The identity on the target acts by the unit comparison after pullback. -/
theorem family_map_unit (f : Y ⟶ X) (A : I → Table X) :
    (familyPullback I f).map ((familyUnit I X).hom.app A) =
      (familyComp I f (𝟙 X)).hom.app A ≫ (familyTransport I (Category.comp_id f) A).hom :=
  funext fun i => map_unit f (A i)

/-- The identity on the source acts by the other unit comparison. -/
theorem family_unit_pullback (f : Y ⟶ X) (A : I → Table X) :
    (familyUnit I Y).hom.app ((familyPullback I f).obj A) =
      (familyComp I (𝟙 Y) f).hom.app A ≫ (familyTransport I (Category.id_comp f) A).hom :=
  funext fun i => unit_pullback f (A i)

/-- The two paths for three coefficient changes agree in the product category. -/
theorem family_associativity (q : W ⟶ Z) (f : Z ⟶ Y) (g : Y ⟶ X) (A : I → Table X) :
    (familyPullback I q).map ((familyComp I f g).hom.app A) ≫
        (familyComp I q (f ≫ g)).hom.app A =
      (familyComp I q f).hom.app ((familyPullback I g).obj A) ≫
        (familyComp I (q ≫ f) g).hom.app A ≫
          (familyTransport I (Category.assoc q f g) A).hom :=
  funext fun i => associativity q f g (A i)

open FunctionGraph TopologicalSpace in
/-- The small gluing tests in a table imply unique gluing for a cover
indexed in any universe. The resulting section has the original table
values on every member of the cover. -/
theorem Table.glue_all (A : Table X) {ι : Type t} (U : ι → X.Opens)
    (s : ∀ i, A.carrier (U i))
    (h : ∀ i j, value (A.res (Opens.infLELeft (U i) (U j))) (s i) =
      value (A.res (Opens.infLERight (U i) (U j))) (s j)) :
    ∃! x : A.carrier (iSup U), ∀ i, value (A.res (Opens.leSupr U i)) x = s i := by
  let sf : ∀ i, Γ(assemble A, U i) := fun i => s i
  have c : (assemble A).presheaf.IsCompatible U sf := by
    intro i j
    exact h i j
  obtain ⟨x, hx, unique⟩ := (assemble A).isSheaf.isSheafUniqueGluing U sf c
  exact ⟨x, fun i => hx i, fun y hy => unique y (fun i => hy i)⟩

end SHIGURE.Reconstruction.ModuleSheaf
