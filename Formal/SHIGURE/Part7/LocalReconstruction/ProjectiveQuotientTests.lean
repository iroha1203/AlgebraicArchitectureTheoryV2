import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientChange
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientGraphs
import Formal.SHIGURE.Part7.LocalReconstruction.PolynomialGraphs

/-! # Equality subfunctors over every changed coefficient algebra

## Implementation notes

The changed graph is constructed by restricting the original table to
algebras over the new coefficient ring. All ambient tuples correspond
before imposing the equations. The quotient test then proves that the
reconstructed algebra map is precisely the tensor extension of the original.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveEquation

open Polynomial.Graph SymmetricAlgebra

noncomputable section

variable {R : Type u} [CommRing R] (P : Presentation R)
  (S : Type u) [CommRing S] [Algebra R S]

namespace Presentation

/-- Restricting a test identifies all assignments by scalar extension of duals. -/
def testTuple (A : CommAlgCat.{u} S) :
    (P.change S).Tuple A ≃ P.Tuple (restrictTest (algebraMap R S) A) := by
  letI : Algebra R A := Algebra.compHom A (algebraMap R S)
  letI : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq' rfl
  exact ((P.extendDual S).symm.arrowCongr (LinearEquiv.refl S A)).toEquiv.trans
    (LinearMap.liftBaseChangeEquiv S).symm.toEquiv

/-- Each old linear form is read through its actual scalar extension. -/
theorem testTuple_apply (A : CommAlgCat.{u} S) (x : (P.change S).Tuple A)
    (l : Module.Dual R P.ambient) :
    P.testTuple S A x l = x (P.extendForm S l) := rfl

/-- The comparison retains every ambient evaluation, whether or not a point
will satisfy the equations. -/
theorem testTuple_eval (A : CommAlgCat.{u} S) (x : (P.change S).Tuple A)
    (p : Sym R P.ambient) :
    SymmetricAlgebra.lift (P.testTuple S A x) p = SymmetricAlgebra.lift x (P.extendSym S p) := by
  letI : Algebra R A := Algebra.compHom A (algebraMap R S)
  letI : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq' rfl
  have h : SymmetricAlgebra.lift (P.testTuple S A x) =
      ((SymmetricAlgebra.lift x).restrictScalars R).comp (P.extendSym S) := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro l
    change SymmetricAlgebra.lift (P.testTuple S A x) (ι R _ l) =
      SymmetricAlgebra.lift x (P.extendSym S (ι R _ l))
    rw [lift_ι_apply, P.extendSym_ι]
    exact (lift_ι_apply x (P.extendForm S l)).symm
  exact DFunLike.congr_fun h p

/-- The original and changed membership observations, with both truth values. -/
theorem holds_change_iff (A : CommAlgCat.{u} S) (x : (P.change S).Tuple A) :
    (P.change S).Holds x ↔ P.Holds (P.testTuple S A x) := by
  rw [holds_iff, holds_iff]
  change P.ideal.map (P.extendSym S).toRingHom ≤ RingHom.ker (SymmetricAlgebra.lift x) ↔ _
  rw [Ideal.map_le_iff_le_comap]
  exact ⟨fun h p hp => (P.testTuple_eval S A x p).trans (h hp),
    fun h p hp => (P.testTuple_eval S A x p).symm.trans (h hp)⟩

/-- The changed solution functor is the restriction of the original one. -/
def testEquiv (A : CommAlgCat.{u} S) :
    (P.change S).Point A ≃ P.Point (restrictTest (algebraMap R S) A) :=
  Equiv.subtypeEquiv (P.testTuple S A) (P.holds_change_iff S A)

/-- All substitutions commute with this identification of test points. -/
theorem ev_mapCoord (A : CommAlgCat.{u} S) (x : (P.change S).Point A) (p : P.Coord) :
    (P.change S).ev x (P.mapCoord S p) = P.ev (P.testEquiv S A x) p := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective p
  exact (P.testTuple_eval S A x.val q).symm

/-- Restriction commutes with transport along all test maps. -/
theorem testEquiv_push {A B : CommAlgCat.{u} S} (f : A →ₐ[S] B) (x : (P.change S).Point A) :
    P.testEquiv S B ((P.change S).push f x) =
      P.push (restrictTestMap (algebraMap R S) f) (P.testEquiv S A x) := by
  apply (P.pointEquiv _).injective
  apply AlgHom.ext
  intro p
  change P.ev _ p = P.ev _ p
  rw [← P.ev_mapCoord, P.ev_push, Presentation.ev_push, AlgHom.comp_apply, AlgHom.comp_apply,
    P.ev_mapCoord]
  rfl

end Presentation

namespace Graph

variable {P} {Q U : Presentation R}

/-- Restrict the original readings to tests over the new ring. -/
def change (G : Graph P Q) : Graph (P.change S) (Q.change S) where
  table := MapTable.read fun A x => (Q.testEquiv S A).symm
    (G.app (restrictTest (algebraMap R S) A) (P.testEquiv S A x))
  naturality {A B} f x := by
    rw [MapTable.apply_read, MapTable.apply_read]
    apply (Q.testEquiv S B).injective
    rw [Q.testEquiv_push, Equiv.apply_symm_apply, Equiv.apply_symm_apply, P.testEquiv_push]
    exact G.naturality (restrictTestMap (algebraMap R S) f) _

/-- Every restricted graph test has the original output in restricted coordinates. -/
theorem app_change (G : Graph P Q) (A : CommAlgCat.{u} S) (x : (P.change S).Point A) :
    Q.testEquiv S A ((G.change S).app A x) =
      G.app (restrictTest (algebraMap R S) A) (P.testEquiv S A x) := by
  change Q.testEquiv S A ((G.change S).table.apply A x) = _
  simp only [change, MapTable.apply_read, Equiv.apply_symm_apply]

/-- On each original class the actual graph transport gives the algebraic
coefficient square, by using the changed quotient as a test algebra. -/
theorem pull_change_mapCoord (G : Graph P Q) (q : Q.Coord) :
    (G.change S).pull (Q.mapCoord S q) = P.mapCoord S (G.pull q) := by
  let A := CommAlgCat.of S (P.change S).Coord
  change (Q.change S).ev ((G.change S).app A (P.change S).universal) (Q.mapCoord S q) = _
  rw [Q.ev_mapCoord S A, app_change S G A, G.ev_app, AlgHom.comp_apply,
    ← P.ev_mapCoord S A, Presentation.ev_universal]
  rfl

/-- Theorem 22.2a(3). Assembly of the original restricted table is exactly
the transported quotient homomorphism. -/
theorem pull_change (G : Graph P Q) :
    (G.change S).pull = Presentation.changeHom S G.pull := by
  apply Q.mapCoord_ext
  intro q
  rw [pull_change_mapCoord S G, Presentation.changeHom_mapCoord]

/-- Every ambient representative extends to a representative of the same reading. -/
theorem Represents.change {G : Graph P Q} {l : Module.Dual R Q.ambient} {p : Sym R P.ambient}
    (h : G.Represents l p) :
    (G.change S).Represents (Q.extendForm S l) (P.extendSym S p) := by
  rw [represents_iff, ← P.mapCoord_classOf, ← Q.mapCoord_coord, pull_change_mapCoord S G,
    (G.represents_iff l p).mp h]

/-- Restriction preserves relational composition. -/
theorem change_comp (G : Graph P Q) (H : Graph Q U) :
    (G.comp H).change S = (G.change S).comp (H.change S) := by
  apply ext
  intro A x
  apply (U.testEquiv S A).injective
  rw [app_change, app_comp, app_comp, app_change, app_change]

/-- Restriction preserves all identity tests. -/
theorem change_identity (P : Presentation R) :
    (identity P).change S = identity (P.change S) := by
  apply ext
  intro A x
  apply (P.testEquiv S A).injective
  rw [app_change, app_identity, app_identity]

end Graph

end

end SHIGURE.Reconstruction.ProjectiveEquation
