import Formal.SHIGURE.Part7.LocalReconstruction.QuotientCoherence

/-! # Equation diagrams and supported restrictions

## Implementation notes

An index category presents named carriers, operations between them, and
the equalities on composites. Its natural transformations are all
comparison families preserving these operations. Precomposition retains
any specified subdiagram together with its input and output declarations.
The strict functor equations for individual equation carriers extend to
these diagrams, including every component of each comparison.
-/

universe u v w y z

namespace SHIGURE.Reconstruction.Equation.Diagram

open CategoryTheory CategoryTheory.Functor

noncomputable section

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  (D : Type v) [Category.{w} D]

/-- Retain every primitive ideal and read each named arrow on solutions. -/
def read (R : Type u) [CommRing R] : (D ⥤ Presentation R) ⥤ (D ⥤ Domain R) :=
  (whiskeringRight D _ _).obj (reading R)

/-- Assemble the declarations, the quotient arrows and all natural comparisons. -/
def assemble (R : Type u) [CommRing R] : (D ⥤ Domain R) ⥤ (D ⥤ Presentation R) :=
  (whiskeringRight D _ _).obj (assembly R)

/-- All original arrows and every natural comparison are recovered. -/
theorem read_assemble (R : Type u) [CommRing R] :
    read D R ⋙ assemble D R = 𝟭 (D ⥤ Presentation R) :=
  congrArg (whiskeringRight D _ _).obj (reading_assembly R)

/-- Both membership observations and every natural graph are recovered on all diagrams. -/
theorem assemble_read (R : Type u) [CommRing R] :
    assemble D R ⋙ read D R = 𝟭 (D ⥤ Domain R) :=
  congrArg (whiskeringRight D _ _).obj (assembly_reading R)

/-- Theorem 22.2a(3). Families of named equality carriers and their prescribed
commutative diagrams have the same full comparison category in both presentations. -/
def equivalence (R : Type u) [CommRing R] : (D ⥤ Presentation R) ≌ (D ⥤ Domain R) :=
  CategoryTheory.Equivalence.mk (read D R) (assemble D R)
    (eqToIso (read_assemble D R).symm) (eqToIso (assemble_read D R))

/-- Coefficient change of the entire local diagram. -/
def coefficients (φ : R →+* S) : (D ⥤ Domain R) ⥤ (D ⥤ Domain S) :=
  (whiskeringRight D _ _).obj (Domain.coefficients φ)

/-- Coefficient change of the entire diagram of quotient homomorphisms. -/
def nativeCoefficients (φ : R →+* S) : (D ⥤ Presentation R) ⥤ (D ⥤ Presentation S) :=
  (whiskeringRight D _ _).obj (Presentation.coefficients φ)

/-- The diagram assembly square commutes at every ring homomorphism. -/
theorem coefficients_assemble (φ : R →+* S) :
    coefficients D φ ⋙ assemble D S = assemble D R ⋙ nativeCoefficients D φ :=
  congrArg (whiskeringRight D _ _).obj (coefficients_assembly φ)

/-- The diagram reading square commutes at every ring homomorphism. -/
theorem read_coefficients (φ : R →+* S) :
    read D R ⋙ coefficients D φ = nativeCoefficients D φ ⋙ read D S :=
  congrArg (whiskeringRight D _ _).obj (reading_coefficients φ)

/-- The local unit comparison is the one on individual named declarations. -/
theorem coefficients_id (R : Type u) [CommRing R] :
    coefficients D (RingHom.id R) = 𝟭 (D ⥤ Domain R) :=
  congrArg (whiskeringRight D _ _).obj (Domain.coefficients_id R)

/-- The local composition comparison is the one on individual named declarations. -/
theorem coefficients_comp (φ : R →+* S) (ψ : S →+* T) :
    coefficients D φ ⋙ coefficients D ψ = coefficients D (ψ.comp φ) :=
  congrArg (whiskeringRight D _ _).obj (Domain.coefficients_comp φ ψ)

variable {D} {E : Type y} [Category.{z} E]

/-- Restricted diagrams retain the graphical comparison at the selected declaration. -/
theorem assemble_map_app {X Y : D ⥤ Domain R} (f : X ⟶ Y) (i : D) :
    ((assemble D R).map f).app i = Graph.pull (f.app i) := rfl

/-- The naturality square of a local comparison is precisely preservation of each
primitive application on every algebra, without any invertibility requirement. -/
theorem preserves {X Y : D ⥤ Domain R} (f : X ⟶ Y) {i j : D} (a : i ⟶ j)
    (A : CommAlgCat.{u} R) (x : (X.obj i).presentation.Point A) :
    Graph.app (f.app j) A (Graph.app (X.map a) A x) =
      Graph.app (Y.map a) A (Graph.app (f.app i) A x) := by
  have h : Graph.comp (X.map a) (f.app j) = Graph.comp (f.app i) (Y.map a) :=
    f.naturality a
  rw [← Graph.app_comp, ← Graph.app_comp, h]

/-- Reading commutes with restriction along any map retaining the prescribed supports. -/
theorem read_restrict (R : Type u) [CommRing R] (k : E ⥤ D) :
    read D R ⋙ (whiskeringLeft E D (Domain R)).obj k =
      (whiskeringLeft E D (Presentation R)).obj k ⋙ read E R := rfl

/-- Assembly commutes with the same restriction, including each comparison component. -/
theorem assemble_restrict (R : Type u) [CommRing R] (k : E ⥤ D) :
    assemble D R ⋙ (whiskeringLeft E D (Presentation R)).obj k =
      (whiskeringLeft E D (Domain R)).obj k ⋙ assemble E R := rfl

/-- Coefficient change commutes with support restriction on the full local category. -/
theorem coefficients_restrict (φ : R →+* S) (k : E ⥤ D) :
    coefficients D φ ⋙ (whiskeringLeft E D (Domain S)).obj k =
      (whiskeringLeft E D (Domain R)).obj k ⋙ coefficients E φ := rfl

end

end SHIGURE.Reconstruction.Equation.Diagram
