import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientCoherence

/-! # Supported diagrams of finite projective equation carriers

## Implementation notes

The indexing category names the carriers and primitive operations, including
relations on their composites. Restriction by any functor keeps that
functor's prescribed source and target declarations. The naturality equations
for comparisons act on all solution points. The semantic morphisms belong
to the actual category of algebra sheaves with reversed arrows.
We apply the functor laws of postcomposition before instantiating the
coefficient comparisons, so conversion need not unfold algebra sheaves.
-/

universe u v w y z

namespace SHIGURE.Reconstruction.ProjectiveEquation.Diagram

open CategoryTheory CategoryTheory.Functor

noncomputable section

variable {R : Type u} [CommRing R] (D : Type v) [Category.{w} D]

/-- Read the original equations and the tests of all named operations. -/
def read (R : Type u) [CommRing R] : (D ⥤ Presentation R) ⥤ (D ⥤ Domain R) :=
  (whiskeringRight D _ _).obj (reading R)

/-- Assemble the named quotient sheaves, substitutions and all their comparisons. -/
def assemble (R : Type u) [CommRing R] : (D ⥤ Domain R) ⥤ (D ⥤ Presentation R) :=
  (whiskeringRight D _ _).obj (assembly R)

/-- Every actual algebra-sheaf map is recovered. -/
theorem read_assemble (R : Type u) [CommRing R] :
    read D R ⋙ assemble D R = 𝟭 (D ⥤ Presentation R) :=
  (whiskeringRight_obj_comp (E := D) (reading R) (assembly R)).trans
    ((congrArg (whiskeringRight D _ _).obj (reading_assembly R)).trans whiskeringRight_obj_id)

/-- Every original test and every natural comparison are recovered. -/
theorem assemble_read (R : Type u) [CommRing R] :
    assemble D R ⋙ read D R = 𝟭 (D ⥤ Domain R) :=
  (whiskeringRight_obj_comp (E := D) (assembly R) (reading R)).trans
    ((congrArg (whiskeringRight D _ _).obj (assembly_reading R)).trans whiskeringRight_obj_id)

/-- The full diagram categories in Theorem 22.2a(3) are equivalent. -/
def equivalence (R : Type u) [CommRing R] : (D ⥤ Presentation R) ≌ (D ⥤ Domain R) :=
  CategoryTheory.Equivalence.mk (read D R) (assemble D R)
    (eqToIso (read_assemble D R).symm) (eqToIso (assemble_read D R))

variable (S : Type u) [CommRing S] [Algebra R S]

/-- Restrict all tests to algebras over the new coefficient ring. -/
def coefficients : (D ⥤ Domain R) ⥤ (D ⥤ Domain S) :=
  (whiskeringRight D _ _).obj (Domain.coefficients S)

/-- Extend the full diagram of quotient algebra sheaves. -/
def nativeCoefficients : (D ⥤ Presentation R) ⥤ (D ⥤ Presentation S) :=
  (whiskeringRight D _ _).obj (Presentation.coefficients S)

/-- The assembly comparison acts on all diagram arrows. -/
theorem coefficients_assemble :
    coefficients (R := R) D S ⋙ assemble D S = assemble D R ⋙ nativeCoefficients D S :=
  (whiskeringRight_obj_comp (E := D) (Domain.coefficients (R := R) S) (assembly S)).trans
    ((congrArg (whiskeringRight D _ _).obj (coefficients_assembly S)).trans
      (whiskeringRight_obj_comp (assembly R) (Presentation.coefficients S)).symm)

/-- Reading tests commutes with the whole coefficient transport. -/
theorem read_coefficients :
    read D R ⋙ coefficients D S = nativeCoefficients D S ⋙ read D S :=
  (whiskeringRight_obj_comp (E := D) (reading R) (Domain.coefficients S)).trans
    ((congrArg (whiskeringRight D _ _).obj (reading_coefficients S)).trans
      (whiskeringRight_obj_comp (Presentation.coefficients S) (reading S)).symm)

/-- Apply an identity comparison to all objects and arrows of a diagram. -/
def postUnitIso {A : Type*} [Category A] {F : A ⥤ A} (d : F ≅ 𝟭 A) :
    (whiskeringRight D _ _).obj F ≅ 𝟭 (D ⥤ A) :=
  (whiskeringRight D _ _).mapIso d

/-- Apply a composition comparison to all objects and arrows of a diagram. -/
def postCompIso {A : Type*} {B : Type*} {C : Type*} [Category A] [Category B] [Category C]
    {F : A ⥤ B} {G : B ⥤ C} {H : A ⥤ C} (d : F ⋙ G ≅ H) :
    (whiskeringRight D _ _).obj F ⋙ (whiskeringRight D _ _).obj G ≅
      (whiskeringRight D _ _).obj H :=
  (whiskeringRight D _ _).mapIso d

/-- The unit comparison on every declaration and every comparison. -/
def unitIso (R : Type u) [CommRing R] :
    coefficients (R := R) D R ≅ 𝟭 (D ⥤ Domain R) :=
  postUnitIso D (Domain.unitIso R)

/-- The canonical composition comparison on every declaration and every comparison. -/
def towerIso (T : Type u) [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T] :
    coefficients (R := R) D S ⋙ coefficients D T ≅ coefficients (R := R) D T :=
  postCompIso D (Domain.towerIso S T)

variable {D} {E : Type y} [Category.{z} E]

/-- The assembled component at a single declaration is the actual map of sheaves. -/
theorem assemble_map_app {X Y : D ⥤ Domain R} (f : X ⟶ Y) (i : D) :
    ((assemble D R).map f).app i =
      Graph.algebraEquiv (X.obj i).presentation (Y.obj i).presentation (f.app i) := rfl

/-- Evaluation of a primitive or composite arrow is substitution of all
target classes by its original semantic pullback. -/
theorem evaluate (X : D ⥤ Presentation R) {i j : D} (a : i ⟶ j)
    (x : (X.obj i).Point S) :
    (X.obj j).ev (Graph.app (((read D R).obj X).map a) S x) =
      ((X.obj i).ev x).comp (((X.obj i).native (X.obj j)).symm (X.map a)) := by
  change (X.obj j).ev (Graph.app ((reading R).map (X.map a)) S x) = _
  obtain ⟨f, h⟩ := ((X.obj i).native (X.obj j)).surjective (X.map a)
  rw [← h, reading_native, Equiv.symm_apply_apply, Graph.ev_app, Graph.pull_read]
  rfl

/-- The comparison preserves each named application, on every test algebra. -/
theorem preserves {X Y : D ⥤ Domain R} (f : X ⟶ Y) {i j : D} (a : i ⟶ j)
    (x : (X.obj i).presentation.Point S) :
    Graph.app (f.app j) S (Graph.app (X.map a) S x) =
      Graph.app (Y.map a) S (Graph.app (f.app i) S x) := by
  have h : Graph.comp (X.map a) (f.app j) = Graph.comp (f.app i) (Y.map a) :=
    f.naturality a
  rw [← Graph.app_comp, ← Graph.app_comp, h]

/-- Precomposition of the indexing diagram commutes with the application
of any functor on the values, both on objects and on transformations. -/
private theorem postcompose_restrict {A : Type*} {B : Type*} [Category A] [Category B] (F : A ⥤ B)
    (k : E ⥤ D) :
    (whiskeringRight D A B).obj F ⋙ (whiskeringLeft E D B).obj k =
      (whiskeringLeft E D A).obj k ⋙ (whiskeringRight E A B).obj F := rfl

/-- Reading retains all specified supports by precomposition. -/
theorem read_restrict (R : Type u) [CommRing R] (k : E ⥤ D) :
    read D R ⋙ (whiskeringLeft E D (Domain R)).obj k =
      (whiskeringLeft E D (Presentation R)).obj k ⋙ read E R :=
  postcompose_restrict (reading R) k

/-- Assembly retains the same supports and comparison components. -/
theorem assemble_restrict (R : Type u) [CommRing R] (k : E ⥤ D) :
    assemble D R ⋙ (whiskeringLeft E D (Presentation R)).obj k =
      (whiskeringLeft E D (Domain R)).obj k ⋙ assemble E R :=
  postcompose_restrict (assembly R) k

/-- Coefficient change commutes with the restriction of all declarations. -/
theorem coefficients_restrict (k : E ⥤ D) :
    coefficients (R := R) D S ⋙ (whiskeringLeft E D (Domain S)).obj k =
      (whiskeringLeft E D (Domain R)).obj k ⋙ coefficients E S :=
  postcompose_restrict (Domain.coefficients S) k

end

end SHIGURE.Reconstruction.ProjectiveEquation.Diagram
