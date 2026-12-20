import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.CategoryTheory.Types.Basic

/-! # One parameter valid over all coefficient algebras

Section 20.3. Each algebra has its own family of realizations, observation
values and candidates. Variation in the algebra may create new realizations
of the given observation value.

## Implementation notes

A point of the candidate functor at R determines compatible parameters over
R-algebras by functoriality. We quantify over arrows of commutative rings
and prove the equivalent formulation with explicit algebra structures.
The two structure maps need not be injective.
-/

universe u v p
namespace SHIGURE.Query

open CategoryTheory

variable {U : CommRingCat.{u} ⥤ Type v} {B : CommRingCat.{u} ⥤ Type v}
  {C : CommRingCat.{u} ⥤ Type p} (q : U ⟶ B)
  (valid : ∀ S, U.obj S → C.obj S → Prop)
  {R : CommRingCat.{u}} (b : B.obj R) (c : C.obj R)

/-- Section 20.3. Every point of the new observation fiber must pass,
including those which do not come from any R-point. -/
def Uniform : Prop :=
  ∀ (S : CommRingCat.{u}) (f : R ⟶ S) (x : U.obj S),
    q.app S x = B.map f b → valid S x (C.map f c)

/-- The quantifiers range over all choices of an algebra structure on
all commutative rings of the given universe. -/
theorem uniform_iff :
    Uniform q valid b c ↔
      ∀ (S : Type u) [CommRing S] [Algebra R S] (x : U.obj (.of S)),
        q.app (.of S) x = B.map (CommRingCat.ofHom (algebraMap R S)) b →
          valid (.of S) x (C.map (CommRingCat.ofHom (algebraMap R S)) c) := by
  constructor
  · exact fun h S _ _ => h (.of S) (CommRingCat.ofHom (algebraMap R S))
  · intro h S f
    letI := f.hom.toAlgebra
    exact h S

/-- Uniform validity includes the entire starting fiber. -/
theorem Uniform.here (h : Uniform q valid b c) (x : U.obj R) (e : q.app R x = b) :
    valid R x c := by
  simpa only [FunctorToTypes.map_id_apply] using h R (𝟙 R) x (by
    rw [FunctorToTypes.map_id_apply, e])

/-- Further coefficient changes preserve the universal condition by
composition of the two base maps. -/
theorem Uniform.change (h : Uniform q valid b c) {S : CommRingCat.{u}} (f : R ⟶ S) :
    Uniform q valid (B.map f b) (C.map f c) := by
  intro T g x hx
  rw [← FunctorToTypes.map_comp_apply] at hx ⊢
  exact h T (f ≫ g) x hx

end SHIGURE.Query
