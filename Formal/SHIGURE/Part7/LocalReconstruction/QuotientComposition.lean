import Formal.SHIGURE.Part7.LocalReconstruction.QuotientGraphs
import Mathlib.CategoryTheory.Equivalence

/-! # The category of equation graphs and the quotient-algebra category

## Implementation notes

The named equation presentations are retained as objects even when the
resulting quotient algebras happen to be isomorphic. The semantic arrows
are all algebra maps in the contravariant direction. On the local side an
object includes the membership observations, and arrows compose using the
relational rule on finite graphs. The two constructions give strict inverse
functors because the original coordinate names and ideals stay fixed.
-/

universe u

namespace SHIGURE.Reconstruction.Equation

open CategoryTheory

noncomputable section

variable {R : Type u} [CommRing R]

/-- Theorem 22.2a(3). The semantic category retains all quotient algebra maps,
including maps with no inverse and maps between different ranks. -/
instance presentationCategory : Category (Presentation R) where
  Hom P Q := Q.Coord →ₐ[R] P.Coord
  id P := AlgHom.id R P.Coord
  comp f g := f.comp g
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Theorem 22.2a(3). Membership tables are local objects and natural solution
graphs are the local morphisms. Identity and composition use the point relations. -/
instance domainCategory : Category (Domain R) where
  Hom X Y := Graph X.presentation Y.presentation
  id X := Graph.identity X.presentation
  comp f g := f.comp g
  id_comp f := Graph.ext fun A x => by rw [Graph.app_comp, Graph.app_identity]
  comp_id f := Graph.ext fun A x => by rw [Graph.app_comp, Graph.app_identity]
  assoc f g h := Graph.ext fun A x => by simp only [Graph.app_comp]

/-- Assemble the declared equations and recover each arrow at the generic tuple. -/
def assembly (R : Type u) [CommRing R] : Domain R ⥤ Presentation R where
  obj D := D.presentation
  map G := G.pull
  map_id D := Graph.pull_identity D.presentation
  map_comp G H := Graph.pull_comp G H

/-- Read the membership tests and the finite parts of every pointwise graph. -/
def reading (R : Type u) [CommRing R] : Presentation R ⥤ Domain R where
  obj := Domain.read
  map f := Graph.read f
  map_id P := by
    apply (Graph.equiv P P).symm.injective
    change (Graph.read (AlgHom.id R P.Coord)).pull = (Graph.identity P).pull
    rw [Graph.pull_read, Graph.pull_identity]
  map_comp {P Q U} f g := by
    apply (Graph.equiv P U).symm.injective
    change (Graph.read (f.comp g)).pull = ((Graph.read f).comp (Graph.read g)).pull
    rw [Graph.pull_read, Graph.pull_comp, Graph.pull_read, Graph.pull_read]

/-- Equality of assembled arrows suffices to recover every finite comparison graph. -/
theorem assembly_injective {X Y : Domain R} :
    Function.Injective ((assembly R).map (X := X) (Y := Y)) :=
  (Graph.equiv X.presentation Y.presentation).symm.injective

/-- Reading and then assembling returns every presentation and its actual algebra maps. -/
theorem reading_assembly (R : Type u) [CommRing R] :
    reading R ⋙ assembly R = 𝟭 (Presentation R) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro P Q f
  exact Graph.pull_read f

/-- Assembling and then reading returns all the local membership tables and graph slots. -/
theorem assembly_reading (R : Type u) [CommRing R] :
    assembly R ⋙ reading R = 𝟭 (Domain R) := by
  refine CategoryTheory.Functor.ext Domain.read_presentation ?_
  intro X Y f
  apply assembly_injective
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Graph.pull_read f.pull

/-- Theorem 22.2a(3). The finite tables occupy the larger universe of tests.
The category equivalence retains fixed ranks, equations and arbitrary arrows. -/
def equivalence (R : Type u) [CommRing R] : Presentation R ≌ Domain R :=
  CategoryTheory.Equivalence.mk (reading R) (assembly R)
    (eqToIso (reading_assembly R).symm) (eqToIso (assembly_reading R))

/-- Reading commutes with every composition of quotient homomorphisms. -/
theorem read_comp {P Q U : Presentation R} (f : Q.Coord →ₐ[R] P.Coord)
    (g : U.Coord →ₐ[R] Q.Coord) :
    Graph.read (f.comp g) = (Graph.read f).comp (Graph.read g) :=
  (reading R).map_comp (X := P) (Y := Q) (Z := U) f g

end

end SHIGURE.Reconstruction.Equation
