import Formal.SHIGURE.Part7.LocalReconstruction.EquivalenceComparisons
import Formal.SHIGURE.Part3.SemanticChanges.CoefficientTheoryFamily

/-! # Five comparisons for a family of equivalences (§22.2)

## Implementation notes

Use the actual five comparison maps of Setting 7.1. Each local map is
characterized by the two pasted squares for reading and assembly, with
the real unit and composition isomorphisms on the native side. This
characterization determines the local map even when the tables use a
larger universe or the original functors carry nontrivial constraints.
Replacing the squares by equality on objects would lose this information.
-/

noncomputable section

universe b j h i v u w z

namespace SHIGURE.Reconstruction.EquivalenceFamily

open CategoryTheory CategoryTheory.Functor SemanticChanges EquivalenceTransport

variable {B : Type b} [Category.{h} B] {J : Type j} [Category.{i} J]
    (F : CoefficientTheoryFamily.{b,j,h,i,v,u} B J)
    {L : B → J → Cat.{w,z}} (e : ∀ R X, F.fiber R X ≌ L R X)
    {X Y Z : J} {R S T : B}

/-- Pull back a local object, retaining the entire action on local arrows. -/
def pull (R : B) (f : X ⟶ Y) : L R Y ⥤ L R X :=
  transport (e R Y) (e R X) (F.theoryPullback R f)

/-- The comparison of pulling back before and after reading. -/
def pullReading (R : B) (f : X ⟶ Y) :
    (e R Y).functor ⋙ pull F e R f ≅ F.theoryPullback R f ⋙ (e R X).functor :=
  reading (e R Y) (e R X) (F.theoryPullback R f)

/-- The formula Asm of the local pullback is naturally isomorphic to the
native pullback of Asm, as functors on all local maps. -/
def pullAssembly (R : B) (f : X ⟶ Y) :
    pull F e R f ⋙ (e R X).inverse ≅ (e R Y).inverse ⋙ F.theoryPullback R f :=
  assembly (e R Y) (e R X) (F.theoryPullback R f)

/-- Covariant transport along each allowed coefficient arrow. -/
def change (a : R ⟶ S) (X : J) : L R X ⥤ L S X :=
  transport (e R X) (e S X) (F.coefficientChange a X)

/-- Reading commutes with the given coefficient functor up to the specified map. -/
def changeReading (a : R ⟶ S) (X : J) :
    (e R X).functor ⋙ change F e a X ≅ F.coefficientChange a X ⋙ (e S X).functor :=
  reading (e R X) (e S X) (F.coefficientChange a X)

/-- Assembling after coefficient change uses the same equivalence at the target. -/
def changeAssembly (a : R ⟶ S) (X : J) :
    change F e a X ⋙ (e S X).inverse ≅ (e R X).inverse ⋙ F.coefficientChange a X :=
  assembly (e R X) (e S X) (F.coefficientChange a X)

/-- The local unit in the direction of the theory unit of Setting 7.1. -/
def theoryUnit (R : B) (X : J) : 𝟭 (L R X) ≅ pull F e R (𝟙 X) :=
  comparison (e R X) (e R X) (identity (e R X)) (Iso.refl _) (F.theoryUnit R X)

/-- Both squares characterize the local theory unit, including the
comparison with the actual pullback along the identity interpretation. -/
theorem theoryUnit_iff (R : B) (X : J) (δ : 𝟭 (L R X) ≅ pull F e R (𝟙 X)) :
    δ = theoryUnit F e R X ↔
      isoWhiskerLeft (e R X).functor δ ≪≫ pullReading F e R (𝟙 X) =
        isoWhiskerRight (F.theoryUnit R X) (e R X).functor ∧
      isoWhiskerRight δ (e R X).inverse ≪≫ pullAssembly F e R (𝟙 X) =
        isoWhiskerLeft (e R X).inverse (F.theoryUnit R X) := by
  have q := comparison_squares (e R X) (e R X) (identity (e R X)) (Iso.refl _) (F.theoryUnit R X) δ
  rw [readingAt_refl, assemblyAt_refl, reading_identity,
    assembly_identity] at q
  erw [Iso.refl_trans, Iso.refl_trans] at q
  exact q

/-- Compare the two pullbacks in contravariant order with the direct pullback. -/
def theoryComposition (R : B) (f : X ⟶ Y) (g : Y ⟶ Z) :
    pull F e R g ⋙ pull F e R f ≅ pull F e R (f ≫ g) :=
  comparison (e R Z) (e R X)
    (composition (e R Z) (e R Y) (e R X) (F.theoryPullback R g) (F.theoryPullback R f))
    (Iso.refl _) (F.theoryComposition R f g)

/-- Pasting first for the later interpretation, then for the earlier one,
determines the unique local compositor from the original one. -/
theorem theoryComposition_iff (R : B) (f : X ⟶ Y) (g : Y ⟶ Z)
    (δ : pull F e R g ⋙ pull F e R f ≅ pull F e R (f ≫ g)) :
    δ = theoryComposition F e R f g ↔
      isoWhiskerLeft (e R Z).functor δ ≪≫ pullReading F e R (f ≫ g) =
        (isoWhiskerRight (pullReading F e R g) (pull F e R f) ≪≫
          isoWhiskerLeft (F.theoryPullback R g) (pullReading F e R f)) ≪≫
          isoWhiskerRight (F.theoryComposition R f g) (e R X).functor ∧
      isoWhiskerRight δ (e R X).inverse ≪≫ pullAssembly F e R (f ≫ g) =
        (isoWhiskerLeft (pull F e R g) (pullAssembly F e R f) ≪≫
          isoWhiskerRight (pullAssembly F e R g) (F.theoryPullback R f)) ≪≫
          isoWhiskerLeft (e R Z).inverse (F.theoryComposition R f g) := by
  have q := comparison_squares (e R Z) (e R X)
    (composition (e R Z) (e R Y) (e R X) (F.theoryPullback R g) (F.theoryPullback R f))
    (Iso.refl _) (F.theoryComposition R f g) δ
  rw [readingAt_refl, assemblyAt_refl,
    reading_composition, assembly_composition] at q
  exact q

/-- Coefficient units have the opposite direction from theory units. -/
def coefficientUnit (R : B) (X : J) : change F e (𝟙 R) X ≅ 𝟭 (L R X) :=
  comparison (e R X) (e R X) (Iso.refl _) (identity (e R X)) (F.coefficientUnit R X)

/-- The coefficient identity retains both the scalar unitor and its inverse. -/
theorem coefficientUnit_iff (R : B) (X : J) (δ : change F e (𝟙 R) X ≅ 𝟭 (L R X)) :
    δ = coefficientUnit F e R X ↔
      isoWhiskerLeft (e R X).functor δ =
        changeReading F e (𝟙 R) X ≪≫ isoWhiskerRight (F.coefficientUnit R X) (e R X).functor ∧
      isoWhiskerRight δ (e R X).inverse =
        changeAssembly F e (𝟙 R) X ≪≫ isoWhiskerLeft (e R X).inverse (F.coefficientUnit R X) := by
  have q := comparison_squares (e R X) (e R X) (Iso.refl _) (identity (e R X))
    (F.coefficientUnit R X) δ
  rw [readingAt_refl, assemblyAt_refl, reading_identity,
    assembly_identity] at q
  erw [Iso.trans_refl, Iso.trans_refl] at q
  exact q

/-- Compare successive coefficient changes with a single change. -/
def coefficientComposition (a : R ⟶ S) (c : S ⟶ T) (X : J) :
    change F e a X ⋙ change F e c X ≅ change F e (a ≫ c) X :=
  comparison (e R X) (e T X)
    (composition (e R X) (e S X) (e T X) (F.coefficientChange a X) (F.coefficientChange c X))
    (Iso.refl _) (F.coefficientComposition a c X)

/-- On either side the two consecutive squares give exactly the same
coefficient compositor after moving to its new endpoints. -/
theorem coefficientComposition_iff (a : R ⟶ S) (c : S ⟶ T) (X : J)
    (δ : change F e a X ⋙ change F e c X ≅ change F e (a ≫ c) X) :
    δ = coefficientComposition F e a c X ↔
      isoWhiskerLeft (e R X).functor δ ≪≫ changeReading F e (a ≫ c) X =
        (isoWhiskerRight (changeReading F e a X) (change F e c X) ≪≫
          isoWhiskerLeft (F.coefficientChange a X) (changeReading F e c X)) ≪≫
          isoWhiskerRight (F.coefficientComposition a c X) (e T X).functor ∧
      isoWhiskerRight δ (e T X).inverse ≪≫ changeAssembly F e (a ≫ c) X =
        (isoWhiskerLeft (change F e a X) (changeAssembly F e c X) ≪≫
          isoWhiskerRight (changeAssembly F e a X) (F.coefficientChange c X)) ≪≫
          isoWhiskerLeft (e R X).inverse (F.coefficientComposition a c X) := by
  have q := comparison_squares (e R X) (e T X)
    (composition (e R X) (e S X) (e T X) (F.coefficientChange a X) (F.coefficientChange c X))
    (Iso.refl _) (F.coefficientComposition a c X) δ
  rw [readingAt_refl, assemblyAt_refl,
    reading_composition, assembly_composition] at q
  exact q

/-- The actual mixed map compares the two orders of interpretation and coefficient change. -/
def interchange (a : R ⟶ S) (f : X ⟶ Y) :
    pull F e R f ⋙ change F e a X ≅ change F e a Y ⋙ pull F e S f :=
  comparison (e R Y) (e S X)
    (composition (e R Y) (e R X) (e S X) (F.theoryPullback R f) (F.coefficientChange a X))
    (composition (e R Y) (e S Y) (e S X) (F.coefficientChange a Y) (F.theoryPullback S f))
    (F.interchange a f)

/-- The two orders have different intermediate fibers. Both pasted
squares use exactly those fibers and the original strong naturality map. -/
theorem interchange_iff (a : R ⟶ S) (f : X ⟶ Y)
    (δ : pull F e R f ⋙ change F e a X ≅ change F e a Y ⋙ pull F e S f) :
    δ = interchange F e a f ↔
      isoWhiskerLeft (e R Y).functor δ ≪≫
        isoWhiskerRight (changeReading F e a Y) (pull F e S f) ≪≫
          isoWhiskerLeft (F.coefficientChange a Y) (pullReading F e S f) =
        (isoWhiskerRight (pullReading F e R f) (change F e a X) ≪≫
          isoWhiskerLeft (F.theoryPullback R f) (changeReading F e a X)) ≪≫
          isoWhiskerRight (F.interchange a f) (e S X).functor ∧
      isoWhiskerRight δ (e S X).inverse ≪≫
        isoWhiskerLeft (change F e a Y) (pullAssembly F e S f) ≪≫
          isoWhiskerRight (changeAssembly F e a Y) (F.theoryPullback S f) =
        (isoWhiskerLeft (pull F e R f) (changeAssembly F e a X) ≪≫
          isoWhiskerRight (pullAssembly F e R f) (F.coefficientChange a X)) ≪≫
          isoWhiskerLeft (e R Y).inverse (F.interchange a f) := by
  have q := comparison_squares (e R Y) (e S X)
    (composition (e R Y) (e R X) (e S X) (F.theoryPullback R f) (F.coefficientChange a X))
    (composition (e R Y) (e S Y) (e S X) (F.coefficientChange a Y) (F.theoryPullback S f))
    (F.interchange a f) δ
  rw [reading_composition, reading_composition,
    assembly_composition, assembly_composition] at q
  exact q

end SHIGURE.Reconstruction.EquivalenceFamily
