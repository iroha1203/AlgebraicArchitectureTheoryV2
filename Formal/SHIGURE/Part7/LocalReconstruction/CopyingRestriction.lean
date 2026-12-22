import Formal.SHIGURE.Part7.LocalReconstruction.CopyingReconstruction
import Formal.SHIGURE.Part7.LocalReconstruction.SheafChange

/-! # Coefficient and declaration restriction for copying (Theorem 22.2a)

## Implementation notes

The comparison transports the original restriction of locally split
models. Pulling back one splitting cover preserves the single simultaneous
comparison on every piece. An explicit calculation on morphisms shows
that coefficient change retains arbitrary natural graphs on the new test
schemes. The selected presentation restriction uses the given inclusion
of declaration contexts, retaining its support and retyping information.
-/

namespace SHIGURE.Reconstruction.CopyingTables

open CategoryTheory AlgebraicGeometry Opposite SHIGURE.Copying SheafTables

universe u

noncomputable section

variable {X Y Z : Scheme.{u}} {T : Theory.{u}}

/-- Coefficient change on the copying table category. -/
def pull (T : Theory.{u}) (g : Y ⟶ X) : Models T X ⥤ Models T Y :=
  ChangeTables.along (iso T X) (iso T Y) (restrictCopyingCoefficients T g)

/-- Its underlying diagram is the restriction to tests over the new coefficients. -/
theorem pull_obj (g : Y ⟶ X) (A : Models T X) :
    ((pull T g).obj A).obj = restrict g A.obj := rfl

/-- A single simultaneous splitting survives base change. The semantic
coefficient theorem uses the pullback of the given covering family. -/
theorem simultaneous_pull (g : Y ⟶ X) {A : TablesOn T.signature X}
    (h : Simultaneous T A) : Simultaneous T (restrict g A) := by
  rw [simultaneous_iff, assemble_restrict]
  exact isZariskiSplit_restrictCoefficients T g ((simultaneous_iff T A).mp h)

/-- The reading square commutes on objects and all morphisms. -/
theorem reading_pull (T : Theory.{u}) (g : Y ⟶ X) :
    reading T X ⋙ pull T g = restrictCopyingCoefficients T g ⋙ reading T Y :=
  ChangeTables.reading (iso T X) (iso T Y) _

/-- The assembly square uses the actual restriction functor of Chapter 4. -/
theorem pull_assembly (T : Theory.{u}) (g : Y ⟶ X) :
    pull T g ⋙ assembly T Y = assembly T X ⋙ restrictCopyingCoefficients T g :=
  ChangeTables.assembly (iso T X) (iso T Y) _

/-- The unit comparison after reading every table. -/
theorem pull_id (T : Theory.{u}) (X : Scheme.{u}) : pull T (𝟙 X) = 𝟭 _ := by
  rw [pull, restrictCopyingCoefficients_id]
  exact ChangeTables.along_id _

/-- Changing coefficients twice is the restriction along the composite. -/
theorem pull_comp (T : Theory.{u}) (f : Y ⟶ X) (g : Z ⟶ Y) :
    pull T f ⋙ pull T g = pull T (g ≫ f) := by
  rw [pull, pull, pull, ChangeTables.along_comp, restrictCopyingCoefficients_comp]

/-- Restricting the reading isomorphism to any admitted class recovers
exactly the same comparison graphs on the underlying objects. -/
theorem reading_forget {C : Type (u + 1)} [Category.{u} C]
    {σ : Signature.{u}} {J : GrothendieckTopology C}
    (P : ObjectProperty (Diagram σ J)) (Q : ObjectProperty (SheafStructure σ J))
    (h : ∀ A, P A ↔ Q A.assemble) :
    (Diagram.restrictedIso P Q h).hom.toFunctor ⋙ P.ι = Q.ι ⋙ Diagram.reading σ J := by
  let e := Diagram.restrictedIso P Q h
  let d := Diagram.iso σ J
  have hi : P.ι.toCatHom = e.inv ≫ Q.ι.toCatHom ≫ d.hom := by
    rw [← Category.assoc]
    change P.ι.toCatHom = (P.ι.toCatHom ≫ d.inv) ≫ d.hom
    rw [Category.assoc, d.inv_hom_id, Category.comp_id]
  have he : e.hom ≫ P.ι.toCatHom = Q.ι.toCatHom ≫ d.hom := by
    rw [hi, e.hom_inv_id_assoc]
  exact congrArg Cat.Hom.toFunctor he

/-- The full subcategory reading makes no change to the graph of an arrow. -/
theorem reading_map {A B : (zariskiCopyingProperty T X).FullSubcategory} (f : A ⟶ B) :
    ((reading T X).map f).hom = (Diagram.reading _ _).map f.hom :=
  eq_of_heq (Functor.hcongr_hom (reading_forget (property T X) (zariskiCopyingProperty T X)
    (property_iff T)) f)

/-- Coefficient change on each arrow retains exactly its original graph output
on the test scheme with composite structural map. -/
theorem pull_value (g : Y ⟶ X) {A B : Models T X} (d : A ⟶ B) (s : T.signature.SortType)
    (U : (Over Y)ᵒᵖ) (x : (A.obj.carrier s).val.obj ((Over.map g).op.obj U)) :
    SheafGraph.value ((((pull T g).map d).hom).val s) U x =
      SheafGraph.value (d.hom.val s) ((Over.map g).op.obj U) x := by
  let f := (restrictCopyingCoefficients T g).map ((assembly T X).map d)
  change SheafGraph.value (((reading T Y).map f).hom.val s) U x = _
  rw [reading_map]
  exact Diagram.reading_value f.hom s U x

section Rings

variable {R S D : Type u} [CommRing R] [CommRing S] [CommRing D]

/-- The coefficient restriction for the given ring homomorphism. -/
def ringPull (T : Theory.{u}) (f : R →+* S) :
    Models T (Spec (CommRingCat.of R)) ⥤ Models T (Spec (CommRingCat.of S)) :=
  pull T (Spec.map (CommRingCat.ofHom f))

/-- The identity ring homomorphism induces the identity on all objects and arrows. -/
theorem ringPull_id (T : Theory.{u}) (R : Type u) [CommRing R] :
    ringPull T (RingHom.id R) = 𝟭 _ := by
  change pull T (Spec.map (𝟙 (CommRingCat.of R))) = _
  rw [Spec.map_id, pull_id]

/-- The composition comparison for arbitrary pairs of ring homomorphisms. -/
theorem ringPull_comp (T : Theory.{u}) (f : R →+* S) (g : S →+* D) :
    ringPull T f ⋙ ringPull T g = ringPull T (g.comp f) := by
  rw [ringPull, ringPull, pull_comp]
  exact congrArg (pull T) (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)).symm

end Rings

open DeclarationContext.Selected

variable {P : PrimitivePresentation.{u}} {V W : DeclarationContext P}

/-- Restriction to declarations retained by an inclusion of selected contexts. -/
def reduct (inside : V ≤ W) (X : Scheme.{u}) : Models (theory W) X ⥤ Models (theory V) X :=
  ChangeTables.along (iso (theory W) X) (iso (theory V) X) (restrictCopyingPresentation inside X)

/-- The reduct uses the actual renaming on each primitive section. -/
theorem reduct_sections (inside : V ≤ W) (A : Models (theory W) X) (U : (Over X)ᵒᵖ) :
    ((reduct inside X).obj A).obj.assemble.sections U =
      (namesOfLE inside).restrict (A.obj.assemble.sections U) :=
  Diagram.reduct_sections (namesOfLE inside) A.obj U

/-- The same inclusion changes the semantic and table presentations compatibly. -/
theorem reading_reduct (inside : V ≤ W) (X : Scheme.{u}) :
    reading (theory W) X ⋙ reduct inside X =
      restrictCopyingPresentation inside X ⋙ reading (theory V) X :=
  ChangeTables.reading (iso (theory W) X) (iso (theory V) X) _

/-- The original comparison between the two orders of restriction on copying models. -/
def reductChange (inside : V ≤ W) (g : Y ⟶ X) :
    reduct inside X ⋙ pull (theory V) g ≅ pull (theory W) g ⋙ reduct inside Y :=
  eqToIso (ChangeTables.along_comp (iso (theory W) X) (iso (theory V) X) (iso (theory V) Y)
    (restrictCopyingPresentation inside X) (restrictCopyingCoefficients (theory V) g)) ≪≫
  ChangeTables.alongIso _ _ (restrictCopyingPresentation_changeIso inside g) ≪≫
  (eqToIso (ChangeTables.along_comp (iso (theory W) X) (iso (theory W) Y) (iso (theory V) Y)
    (restrictCopyingCoefficients (theory W) g) (restrictCopyingPresentation inside Y))).symm

end

end SHIGURE.Reconstruction.CopyingTables
