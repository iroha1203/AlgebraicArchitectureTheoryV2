import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientDiagrams
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientSquares

/-! # Change of coefficients on diagrams of projective equations

## Implementation notes

The indexing category can have arbitrary relations and noninvertible
arrows. Postcomposition sends the comparison squares on single carriers
to squares on whole diagrams. We transport equalities of isomorphisms
before specializing the categories, using the same whiskering functors
that define the comparisons on named diagrams.
-/

universe u v w x y z l

namespace SHIGURE.Reconstruction.ProjectiveEquation.Diagram

open CategoryTheory CategoryTheory.Functor

noncomputable section

variable (D : Type v) [Category.{w} D]

section Pasting

variable {A B C : Type x} {P Q L : Type y}
    [Category.{z} A] [Category.{z} B] [Category.{z} C]
    [Category.{l} P] [Category.{l} Q] [Category.{l} L]

/-- Postcomposition on the diagrams of shape D, kept abstract in the
pasting lemmas to avoid expanding the functor categories of sheaves. -/
private abbrev onDiagrams {M : Type*} {N : Type*} [Category M] [Category N] (F : M ⥤ N) :=
  (whiskeringRight D _ _).obj F

/-- Postcomposition preserves the reading unit diagram. -/
private theorem post_read_unit (E : A ⥤ P) {F : A ⥤ A} {U : P ⥤ P}
    (q : E ⋙ U = F ⋙ E) (c : F ≅ 𝟭 _) (d : U ≅ 𝟭 _)
    (h : isoWhiskerLeft E d ≪≫ E.rightUnitor =
      eqToIso q ≪≫ isoWhiskerRight c E ≪≫ E.leftUnitor)
    (q' : (whiskeringRight D _ _).obj E ⋙ (whiskeringRight D _ _).obj U =
      (whiskeringRight D _ _).obj F ⋙ (whiskeringRight D _ _).obj E) :
    isoWhiskerLeft ((whiskeringRight D _ _).obj E) (postUnitIso D d) ≪≫
        ((whiskeringRight D _ _).obj E).rightUnitor =
      eqToIso q' ≪≫ isoWhiskerRight (postUnitIso D c)
        ((whiskeringRight D _ _).obj E) ≪≫ ((whiskeringRight D _ _).obj E).leftUnitor := by
  have m := congrArg (whiskeringRight D _ _).mapIso h
  simp only [mapIso_trans, eqToIso_map] at m
  exact m

/-- Postcomposition preserves the assembly unit diagram. -/
private theorem post_assemble_unit (I : P ⥤ A) {F : A ⥤ A} {U : P ⥤ P}
    (q : U ⋙ I = I ⋙ F) (c : F ≅ 𝟭 _) (d : U ≅ 𝟭 _)
    (h : isoWhiskerRight d I ≪≫ I.leftUnitor =
      eqToIso q ≪≫ isoWhiskerLeft I c ≪≫ I.rightUnitor)
    (q' : (whiskeringRight D _ _).obj U ⋙ (whiskeringRight D _ _).obj I =
      (whiskeringRight D _ _).obj I ⋙ (whiskeringRight D _ _).obj F) :
    isoWhiskerRight (postUnitIso D d) ((whiskeringRight D _ _).obj I) ≪≫
        ((whiskeringRight D _ _).obj I).leftUnitor =
      eqToIso q' ≪≫ isoWhiskerLeft ((whiskeringRight D _ _).obj I)
        (postUnitIso D c) ≪≫ ((whiskeringRight D _ _).obj I).rightUnitor := by
  have m := congrArg (whiskeringRight D _ _).mapIso h
  simp only [mapIso_trans, eqToIso_map] at m
  exact m

/-- Postcomposition on diagrams preserves right whiskering of isomorphisms. -/
private theorem post_whisker_right {M : Type*} {N : Type*} {O : Type*}
    [Category M] [Category N] [Category O]
    {F G : M ⥤ N} (e : F ≅ G) (H : N ⥤ O) :
    (whiskeringRight D _ _).mapIso (isoWhiskerRight e H) =
      isoWhiskerRight ((whiskeringRight D _ _).mapIso e) (onDiagrams D H) := rfl

/-- Postcomposition on diagrams preserves left whiskering of isomorphisms. -/
private theorem post_whisker_left {M : Type*} {N : Type*} {O : Type*}
    [Category M] [Category N] [Category O]
    (H : M ⥤ N) {F G : N ⥤ O} (e : F ≅ G) :
    (whiskeringRight D _ _).mapIso (isoWhiskerLeft H e) =
      isoWhiskerLeft (onDiagrams D H) ((whiskeringRight D _ _).mapIso e) := rfl

variable {F : A ⥤ B} {G : B ⥤ C} {H : A ⥤ C} {U : P ⥤ Q} {V : Q ⥤ L} {W : P ⥤ L}

/-- The pasted reading diagram is preserved by postcomposition. -/
private theorem post_read_comp (E : A ⥤ P) (J : B ⥤ Q) (K : C ⥤ L)
    (q : E ⋙ U = F ⋙ J) (r : J ⋙ V = G ⋙ K) (z : E ⋙ W = H ⋙ K)
    (c : F ⋙ G ≅ H) (d : U ⋙ V ≅ W)
    (h : isoWhiskerLeft E d ≪≫ eqToIso z =
      (Functor.associator E U V).symm ≪≫ isoWhiskerRight (eqToIso q) V ≪≫
        Functor.associator F J V ≪≫ isoWhiskerLeft F (eqToIso r) ≪≫
        (Functor.associator F G K).symm ≪≫ isoWhiskerRight c K)
    (q' : onDiagrams D E ⋙ onDiagrams D U = onDiagrams D F ⋙ onDiagrams D J)
    (r' : onDiagrams D J ⋙ onDiagrams D V = onDiagrams D G ⋙ onDiagrams D K)
    (z' : onDiagrams D E ⋙ onDiagrams D W = onDiagrams D H ⋙ onDiagrams D K) :
    isoWhiskerLeft (onDiagrams D E) (postCompIso D d) ≪≫ eqToIso z' =
      (Functor.associator (onDiagrams D E) (onDiagrams D U) (onDiagrams D V)).symm ≪≫
        isoWhiskerRight (eqToIso q') (onDiagrams D V) ≪≫
        Functor.associator (onDiagrams D F) (onDiagrams D J) (onDiagrams D V) ≪≫
        isoWhiskerLeft (onDiagrams D F) (eqToIso r') ≪≫
        (Functor.associator (onDiagrams D F) (onDiagrams D G) (onDiagrams D K)).symm ≪≫
        isoWhiskerRight (postCompIso D c) (onDiagrams D K) := by
  have m := congrArg (whiskeringRight D _ _).mapIso h
  simp only [mapIso_trans, post_whisker_left, post_whisker_right, eqToIso_map] at m
  exact m

/-- The pasted assembly diagram is preserved by postcomposition. -/
private theorem post_assemble_comp (E : P ⥤ A) (J : Q ⥤ B) (K : L ⥤ C)
    (q : U ⋙ J = E ⋙ F) (r : V ⋙ K = J ⋙ G) (z : W ⋙ K = E ⋙ H)
    (c : F ⋙ G ≅ H) (d : U ⋙ V ≅ W)
    (h : isoWhiskerRight d K ≪≫ eqToIso z =
      Functor.associator U V K ≪≫ isoWhiskerLeft U (eqToIso r) ≪≫
        (Functor.associator U J G).symm ≪≫ isoWhiskerRight (eqToIso q) G ≪≫
        Functor.associator E F G ≪≫ isoWhiskerLeft E c)
    (q' : onDiagrams D U ⋙ onDiagrams D J = onDiagrams D E ⋙ onDiagrams D F)
    (r' : onDiagrams D V ⋙ onDiagrams D K = onDiagrams D J ⋙ onDiagrams D G)
    (z' : onDiagrams D W ⋙ onDiagrams D K = onDiagrams D E ⋙ onDiagrams D H) :
    isoWhiskerRight (postCompIso D d) (onDiagrams D K) ≪≫ eqToIso z' =
      Functor.associator (onDiagrams D U) (onDiagrams D V) (onDiagrams D K) ≪≫
        isoWhiskerLeft (onDiagrams D U) (eqToIso r') ≪≫
        (Functor.associator (onDiagrams D U) (onDiagrams D J) (onDiagrams D G)).symm ≪≫
        isoWhiskerRight (eqToIso q') (onDiagrams D G) ≪≫
        Functor.associator (onDiagrams D E) (onDiagrams D F) (onDiagrams D G) ≪≫
        isoWhiskerLeft (onDiagrams D E) (postCompIso D c) := by
  have m := congrArg (whiskeringRight D _ _).mapIso h
  simp only [mapIso_trans, post_whisker_left, post_whisker_right, eqToIso_map] at m
  exact m

end Pasting

/-- Unit of the original algebra-sheaf changes on the entire diagram. -/
def nativeUnitIso (R : Type u) [CommRing R] :
    nativeCoefficients (R := R) D R ≅ 𝟭 (D ⥤ Presentation R) :=
  postUnitIso D (Presentation.unitIso R)

/-- Reading transports the unit on each named operation and every natural comparison. -/
theorem read_unit (R : Type u) [CommRing R] :
    isoWhiskerLeft (read D R) (unitIso D R) ≪≫ (read D R).rightUnitor =
      eqToIso (read_coefficients D R) ≪≫ isoWhiskerRight (nativeUnitIso D R) (read D R) ≪≫
        (read D R).leftUnitor :=
  post_read_unit D (reading R) (reading_coefficients R) (Presentation.unitIso R)
    (Domain.unitIso R) (reading_unit R) (read_coefficients D R)

/-- The assembled diagram unit agrees with the semantic unit at every declaration. -/
theorem assemble_unit (R : Type u) [CommRing R] :
    isoWhiskerRight (unitIso D R) (assemble D R) ≪≫ (assemble D R).leftUnitor =
      eqToIso (coefficients_assemble D R) ≪≫ isoWhiskerLeft (assemble D R)
        (nativeUnitIso D R) ≪≫ (assemble D R).rightUnitor :=
  post_assemble_unit D (assembly R) (coefficients_assembly R) (Presentation.unitIso R)
    (Domain.unitIso R) (assembly_unit R) (coefficients_assemble D R)

variable {R : Type u} [CommRing R] (S T : Type u) [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- Composition of the original tensor changes on the entire diagram. -/
def nativeTowerIso :
    nativeCoefficients (R := R) D S ⋙ nativeCoefficients D T ≅ nativeCoefficients (R := R) D T :=
  postCompIso D (Presentation.towerIso S T)

/-- The comparison for a pair of scalar extensions commutes with the
pasted reading square on the entire category of named diagrams. -/
theorem read_tower :
    isoWhiskerLeft (read D R) (towerIso D S T) ≪≫
        eqToIso (read_coefficients (R := R) D T) =
      (Functor.associator (read D R) (coefficients D S) (coefficients D T)).symm ≪≫
        isoWhiskerRight (eqToIso (read_coefficients (R := R) D S)) (coefficients D T) ≪≫
        Functor.associator (nativeCoefficients D S) (read D S) (coefficients D T) ≪≫
        isoWhiskerLeft (nativeCoefficients D S)
          (eqToIso (read_coefficients (R := S) D T)) ≪≫
        (Functor.associator (nativeCoefficients D S) (nativeCoefficients D T)
          (read D T)).symm ≪≫
        isoWhiskerRight (nativeTowerIso D S T) (read D T) :=
  post_read_comp D (reading R) (reading S) (reading T)
    (reading_coefficients S) (reading_coefficients T) (reading_coefficients T)
    (Presentation.towerIso S T) (Domain.towerIso S T) (reading_tower S T)
    (read_coefficients D S) (read_coefficients D T) (read_coefficients D T)

/-- Assembly intertwines the local tower comparison and the canonical
one on the diagrams of algebra sheaves, with all endpoint maps. -/
theorem assemble_tower :
    isoWhiskerRight (towerIso D S T) (assemble D T) ≪≫
        eqToIso (coefficients_assemble (R := R) D T) =
      Functor.associator (coefficients D S) (coefficients D T) (assemble D T) ≪≫
        isoWhiskerLeft (coefficients D S) (eqToIso (coefficients_assemble (R := S) D T)) ≪≫
        (Functor.associator (coefficients D S) (assemble D S)
          (nativeCoefficients D T)).symm ≪≫
        isoWhiskerRight (eqToIso (coefficients_assemble (R := R) D S))
          (nativeCoefficients D T) ≪≫
        Functor.associator (assemble D R) (nativeCoefficients D S)
          (nativeCoefficients D T) ≪≫
        isoWhiskerLeft (assemble D R) (nativeTowerIso D S T) :=
  post_assemble_comp D (assembly R) (assembly S) (assembly T)
    (coefficients_assembly S) (coefficients_assembly T) (coefficients_assembly T)
    (Presentation.towerIso S T) (Domain.towerIso S T) (assembly_tower S T)
    (coefficients_assemble D S) (coefficients_assemble D T) (coefficients_assemble D T)

end

end SHIGURE.Reconstruction.ProjectiveEquation.Diagram
