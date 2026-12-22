import Formal.SHIGURE.Part7.LocalReconstruction.AffineTestSite
import Formal.SHIGURE.Part7.LocalReconstruction.DensePrimitiveRestriction
import Formal.SHIGURE.Part7.LocalReconstruction.DenseSmallSheaf
import Formal.SHIGURE.Part7.LocalReconstruction.SheafChange

/-! # Coefficient change on the actual test algebras (Theorem 22.2a)

## Implementation notes

Along a homomorphism from R to S, an S-algebra is tested as an R-algebra
by composing its structural map. The spectrum functor intertwines this
operation with the relative change of test schemes. Density then proves
continuity on small-valued sheaves. Restriction on diagrams is strict on
identities and composites, and the square with the reading of all relative
models commutes as an equality of functors.
-/

namespace SHIGURE.Reconstruction.AffineTests

open CategoryTheory AlgebraicGeometry Opposite SHIGURE.Copying SheafTables

universe u

noncomputable section

variable {R S T : CommRingCat.{u}}

/-- Retain a test algebra with its structural homomorphism precomposed. -/
def base (g : R ⟶ S) : Site S ⥤ Site R := (Under.map g).op

/-- The retained object is exactly the original ring with its composite coefficient map. -/
theorem base_hom (g : R ⟶ S) (A : Site S) :
    ((base g).obj A).unop.hom = g ≫ A.unop.hom := rfl

/-- The retained transport index has the same underlying homomorphism. -/
theorem base_map (g : R ⟶ S) {A B : Site S} (f : A ⟶ B) :
    ((base g).map f).unop.right = f.unop.right := rfl

/-- Retaining the original coefficient map is the identity. -/
theorem base_id (R : CommRingCat.{u}) : base (𝟙 R) = 𝟭 _ := by
  rw [base, Under.mapId_eq]
  rfl

/-- The order of restriction on tests is contravariant in the base ring. -/
theorem base_comp (f : R ⟶ S) (g : S ⟶ T) : base (f ≫ g) = base g ⋙ base f := by
  rw [base, Under.mapComp_eq]
  rfl

/-- The two test descriptions agree on every object and every arrow. -/
theorem spectrum_change (g : R ⟶ S) :
    base g ⋙ spectrum R = spectrum S ⋙ Over.map (Spec.map g) := by
  fapply CategoryTheory.Functor.ext
  · intro A
    change Over.mk (Spec.map (g ≫ A.unop.hom)) =
      Over.mk (Spec.map A.unop.hom ≫ Spec.map g)
    rw [Spec.map_comp]
  · intro A B k
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.comp_left, Over.eqToHom_left, Over.eqToHom_left]
    change Spec.map k.unop.right = 𝟙 _ ≫ Spec.map k.unop.right ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

/-- Restricting a sheaf on the algebra tests is continuous, as seen by
extending it to general schemes and using the test comparison square. -/
instance continuous (g : R ⟶ S) : Functor.IsContinuous.{u} (base g) (topology S) (topology R) where
  op_comp_isSheaf_of_types P := by
    obtain ⟨Q, ⟨e⟩⟩ := DenseTests.exists_extension (spectrum R) (topology R)
      (Scheme.zariskiTopology.over (Spec R)) (small_cover R) P
    let i := (sheafToPresheaf _ _).mapIso e
    refine Presieve.isSheaf_iso (topology S) (Functor.isoWhiskerLeft (base g).op i) ?_
    change Presieve.IsSheaf (topology S) ((base g ⋙ spectrum R).op ⋙ Q.val)
    rw [spectrum_change]
    letI := Functor.isContinuous_comp (spectrum S) (Over.map (Spec.map g))
      (topology S) (Scheme.zariskiTopology.over (Spec S)) (Scheme.zariskiTopology.over (Spec R))
    exact Functor.op_comp_isSheaf_of_types _ _ _ Q

/-- Equal indexing functors determine the same restriction on objects and arrows. -/
theorem restriction_congr {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    (σ : Signature.{u}) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    {F H : C ⥤ D} [Functor.IsContinuous.{u} F J K] [Functor.IsContinuous.{u} H J K] (h : F = H) :
    DenseTests.restriction F J K σ = DenseTests.restriction H J K σ := by
  subst H
  rfl

/-- Compute composite restrictions before specializing to algebra tests. -/
theorem restriction_comp {C D E : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    [Category.{u} E] (σ : Signature.{u}) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) (L : GrothendieckTopology E)
    (F : C ⥤ D) (G : D ⥤ E)
    [Functor.IsContinuous.{u} F J K] [Functor.IsContinuous.{u} G K L]
    [Functor.IsContinuous.{u} (F ⋙ G) J L] :
    DenseTests.restriction G K L σ ⋙ DenseTests.restriction F J K σ =
      DenseTests.restriction (F ⋙ G) J L σ := rfl

/-- Relative restriction reads the same primitive graphs as precomposition with the map of slices. -/
theorem restriction_over (σ : Signature.{u}) {X Y : Scheme.{u}} (f : X ⟶ Y) :
    restrictStructureFunctor σ f =
      DenseTests.restriction (Over.map f) (Scheme.zariskiTopology.over X)
        (Scheme.zariskiTopology.over Y) σ := rfl

/-- Restrict affine sheaf structures along the actual map on algebra tests. -/
abbrev coefficient (σ : Signature.{u}) (g : R ⟶ S) :=
  DenseTests.restriction (base g) (topology S) (topology R) σ

/-- The unit comparison on all carrier sections, primitives and comparisons. -/
theorem coefficient_id (σ : Signature.{u}) (R : CommRingCat.{u}) :
    coefficient σ (𝟙 R) = 𝟭 _ :=
  restriction_congr σ (topology R) (topology R) (base_id R)

/-- The composition comparison on the test sheaf models. -/
theorem coefficient_comp (σ : Signature.{u}) (f : R ⟶ S) (g : S ⟶ T) :
    coefficient σ f ⋙ coefficient σ g = coefficient σ (f ≫ g) := by
  letI := Functor.isContinuous_comp (base g) (base f) (topology T) (topology S) (topology R)
  exact (restriction_comp σ (topology T) (topology S) (topology R) (base g) (base f)).trans
    (restriction_congr σ (topology T) (topology R) (base_comp f g).symm)

/-- The comparison on actual affine and relative test structures is strict. -/
theorem coefficient_square (σ : Signature.{u}) (g : R ⟶ S) :
    DenseTests.restriction (spectrum R) (topology R) (Scheme.zariskiTopology.over (Spec R)) σ ⋙
      coefficient σ g =
    restrictStructureFunctor σ (Spec.map g) ⋙
      DenseTests.restriction (spectrum S) (topology S) (Scheme.zariskiTopology.over (Spec S)) σ := by
  letI := Functor.isContinuous_comp (base g) (spectrum R) (topology S)
    (topology R) (Scheme.zariskiTopology.over (Spec R))
  letI := Functor.isContinuous_comp (spectrum S) (Over.map (Spec.map g))
    (topology S) (Scheme.zariskiTopology.over (Spec S)) (Scheme.zariskiTopology.over (Spec R))
  rw [restriction_over]
  exact (restriction_comp σ (topology S) (topology R) _ (base g) (spectrum R)).trans
    ((restriction_congr σ (topology S) _ (spectrum_change g)).trans
      (restriction_comp σ (topology S) _ _ (spectrum S) (Over.map (Spec.map g))).symm)

/-- Reindex all finite diagrams, including graph comparisons. -/
def pull (σ : Signature.{u}) (g : R ⟶ S) : Diagram σ (topology R) ⥤ Diagram σ (topology S) :=
  ChangeTables.along (Diagram.iso σ _) (Diagram.iso σ _) (coefficient σ g)

/-- Identity on the algebra tests gives identity on their full tables. -/
theorem pull_id (σ : Signature.{u}) (R : CommRingCat.{u}) : pull σ (𝟙 R) = 𝟭 _ := by
  rw [pull, coefficient_id]
  exact ChangeTables.along_id _

/-- The two-step restriction of any diagram is its composite restriction. -/
theorem pull_comp (σ : Signature.{u}) (f : R ⟶ S) (g : S ⟶ T) :
    pull σ f ⋙ pull σ g = pull σ (f ≫ g) := by
  rw [pull, pull, pull, ChangeTables.along_comp, coefficient_comp]

/-- Read the affine tables of a relative structure. -/
abbrev readTests (σ : Signature.{u}) (R : CommRingCat.{u}) :=
  DenseTests.restriction (spectrum R) (topology R) (Scheme.zariskiTopology.over (Spec R)) σ ⋙
    Diagram.reading σ (topology R)

/-- Theorem 22.2a. Restriction of finite tables commutes with the reading
of the relative sheaf structure before and after changing coefficients. -/
theorem reading_pull (σ : Signature.{u}) (g : R ⟶ S) :
    readTests σ R ⋙ pull σ g = restrictStructureFunctor σ (Spec.map g) ⋙ readTests σ S := by
  have h : Diagram.reading σ _ ⋙ pull σ g = coefficient σ g ⋙ Diagram.reading σ _ :=
    ChangeTables.reading _ _ _
  rw [readTests, readTests, Functor.assoc, h, ← Functor.assoc, coefficient_square, Functor.assoc]

variable {σ : Signature.{u}}

/-- Evaluation on an algebra after restriction retains all the original
section data, including every partial domain and value. -/
theorem pull_sections (g : R ⟶ S) (A : Diagram σ (topology R)) (U : (Site S)ᵒᵖ) :
    ((pull σ g).obj A).assemble.sections U =
      A.assemble.sections ((base g).op.obj U) := by
  change (Diagram.read ((coefficient σ g).obj A.assemble)).assemble.sections U = _
  rw [Diagram.assemble_read]
  rfl

/-- Evaluation of the comparison graph on every input commutes with retaining tests. -/
theorem pull_value (g : R ⟶ S) {A B : Diagram σ (topology R)} (d : A ⟶ B)
    (s : σ.SortType) (U : (Site S)ᵒᵖ) (x : (A.carrier s).val.obj ((base g).op.obj U)) :
    SheafGraph.value (((pull σ g).map d).val s) U x =
      SheafGraph.value (d.val s) ((base g).op.obj U) x :=
  Diagram.reading_value ((coefficient σ g).map (Diagram.assembleHom d)) s U x

end

end SHIGURE.Reconstruction.AffineTests
