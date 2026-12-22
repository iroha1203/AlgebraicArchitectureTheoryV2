import Formal.SHIGURE.Part7.LocalReconstruction.FiniteTables
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Equation subfunctors and their universal points

## Implementation notes

Theorem 22.2a(3) retains the ambient rank and the primitive equation ideal.
Membership is a table indexed by test algebras and tuples. It is checked against
all equations in that ideal. The table need only be preserved in the forward
direction under test maps, as the example over the integers shows. The
universal tuple lives in the full quotient algebra, since passing to its
reduction would change the represented functor.
-/

universe u

namespace SHIGURE.Reconstruction.Equation

open MvPolynomial

noncomputable section

/-- A free presentation of an equality-defined carrier in Theorem 22.2a(3).
The rank and ideal are primitive data. No generators of the ideal are chosen. -/
structure Presentation (R : Type u) [CommRing R] where
  /-- Number of ambient coordinates. -/
  rank : ℕ
  /-- All polynomial equations to impose on these coordinates. -/
  ideal : Ideal (MvPolynomial (Fin rank) R)

namespace Presentation

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] (P : Presentation R)

/-- Equation membership at a test tuple means vanishing of every element of the ideal. -/
def Holds (x : Fin P.rank → S) : Prop := ∀ p ∈ P.ideal, aeval x p = 0

/-- A kernel criterion for membership, including tests with nilpotents. -/
theorem holds_iff (x : Fin P.rank → S) :
    P.Holds x ↔ P.ideal ≤ RingHom.ker (aeval x : MvPolynomial (Fin P.rank) R →ₐ[R] S) :=
  ⟨fun h _ hp => h _ hp, fun h _ hp => h hp⟩

/-- If the equation ideal is principal it suffices to check that equation itself. -/
theorem holds_singleton (p : MvPolynomial (Fin P.rank) R) (h : P.ideal = Ideal.span {p})
    (x : Fin P.rank → S) : P.Holds x ↔ aeval x p = 0 := by
  rw [holds_iff, h, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]

/-- Equation membership is forward preserved by every test algebra homomorphism. -/
theorem holds_map (f : S →ₐ[R] T) {x : Fin P.rank → S} (hx : P.Holds x) :
    P.Holds (f ∘ x) := by
  intro p hp
  exact (comp_aeval_apply x f p).symm.trans ((congrArg f (hx p hp)).trans (map_zero f))

/-- The equation `2x = 0` used at the end of Theorem 22.2a. -/
def twice : Presentation ℤ :=
  ⟨1, Ideal.span {(2 : MvPolynomial (Fin 1) ℤ) * X 0}⟩

/-- Membership of the tuple `1` changes along the canonical map to `𝔽₂`.
This rules out treating membership bits as a natural family of Boolean values. -/
theorem twice_membership :
    let x : Fin twice.rank → ℤ := fun _ => 1
    ¬ twice.Holds x ∧ twice.Holds ((Algebra.ofId ℤ (ZMod 2)) ∘ x) := by
  intro x
  rw [holds_singleton _ (2 * X 0) rfl, holds_singleton _ (2 * X 0) rfl]
  simp only [map_mul, map_ofNat, aeval_X, Function.comp_apply, x, map_one, mul_one]
  decide

/-- The carrier of the equation subfunctor on a test algebra. -/
abbrev Point (S : Type*) [CommRing S] [Algebra R S] :=
  {x : Fin P.rank → S // P.Holds x}

/-- The map of the equation subfunctor on a test algebra homomorphism. -/
def push (f : S →ₐ[R] T) (x : P.Point S) : P.Point T :=
  ⟨f ∘ x.val, P.holds_map f x.property⟩

/-- The quotient coordinate algebra of the equation carrier. -/
abbrev Coord := MvPolynomial (Fin P.rank) R ⧸ P.ideal

/-- The canonical map sending an ambient polynomial to its class. -/
def classOf : MvPolynomial (Fin P.rank) R →ₐ[R] P.Coord :=
  Ideal.Quotient.mkₐ R P.ideal

/-- A class vanishes exactly on the given ideal. -/
theorem classOf_eq_zero (p : MvPolynomial (Fin P.rank) R) :
    P.classOf p = 0 ↔ p ∈ P.ideal :=
  Ideal.Quotient.eq_zero_iff_mem

/-- Two representatives of a coordinate agree precisely modulo the equation ideal. -/
theorem classOf_eq (p q : MvPolynomial (Fin P.rank) R) :
    P.classOf p = P.classOf q ↔ p - q ∈ P.ideal :=
  Ideal.Quotient.eq

/-- Every class has a representative, without a section in the presentation data. -/
theorem classOf_surjective : Function.Surjective P.classOf :=
  Ideal.Quotient.mk_surjective

/-- A tuple on the equation carrier gives a substitution homomorphism out of its quotient. -/
def ev (x : P.Point S) : P.Coord →ₐ[R] S :=
  Ideal.Quotient.liftₐ P.ideal (aeval x.val) x.property

/-- Simp evaluates a quotient class by ambient polynomial substitution at the given tuple. -/
@[simp] theorem ev_classOf (x : P.Point S) (p : MvPolynomial (Fin P.rank) R) :
    P.ev x (P.classOf p) = aeval x.val p := rfl

/-- Simp evaluates a variable class to the indicated coordinate of the tuple. -/
@[simp] theorem ev_X (x : P.Point S) (i : Fin P.rank) :
    P.ev x (P.classOf (X i)) = x.val i :=
  aeval_X x.val i

/-- Conversely the coordinate images of a homomorphism satisfy all the equations. -/
def pointOf (f : P.Coord →ₐ[R] S) : P.Point S :=
  ⟨fun i => f (P.classOf (X i)), by
    intro p hp
    change aeval ((f.comp P.classOf) ∘ X) p = 0
    rw [← aeval_unique (f.comp P.classOf), AlgHom.comp_apply,
      (P.classOf_eq_zero p).mpr hp, map_zero]⟩

/-- Simp cancels recovery after substitution and retains the point with its membership proof. -/
@[simp] theorem pointOf_ev (x : P.Point S) : P.pointOf (P.ev x) = x :=
  Subtype.ext (funext (P.ev_X x))

/-- Simp cancels substitution after taking variable images and leaves the original algebra map. -/
@[simp] theorem ev_pointOf (f : P.Coord →ₐ[R] S) : P.ev (P.pointOf f) = f := by
  apply Ideal.Quotient.algHom_ext R
  ext i
  exact P.ev_X (P.pointOf f) i

/-- Theorem 22.2a(3). Every test point is represented by a unique substitution. -/
def pointEquiv (S : Type*) [CommRing S] [Algebra R S] : P.Point S ≃ (P.Coord →ₐ[R] S) where
  toFun := P.ev
  invFun := P.pointOf
  left_inv := P.pointOf_ev
  right_inv := P.ev_pointOf

/-- Equality of quotient homomorphisms can be tested on coordinate classes. -/
theorem hom_ext {f g : P.Coord →ₐ[R] S}
    (h : ∀ i, f (P.classOf (X i)) = g (P.classOf (X i))) : f = g :=
  (P.pointEquiv S).symm.injective (Subtype.ext (funext h))

/-- Substitution respects transport along every test algebra homomorphism. -/
theorem ev_push (f : S →ₐ[R] T) (x : P.Point S) :
    P.ev (P.push f x) = f.comp (P.ev x) := by
  apply P.hom_ext
  intro i
  rw [ev_X, AlgHom.comp_apply, ev_X]
  rfl

/-- The universal tuple in the quotient itself, with its membership proof. -/
def universal : P.Point P.Coord := P.pointOf (AlgHom.id R _)

/-- Its coordinates are literally the classes of the original variables. -/
theorem universal_val (i : Fin P.rank) : P.universal.val i = P.classOf (X i) := rfl

/-- Simp reduces substitution at the universal point to the identity algebra map. -/
@[simp] theorem ev_universal : P.ev P.universal = AlgHom.id R _ :=
  P.ev_pointOf _

/-- Every tuple is the image of the universal tuple by the corresponding test map. -/
theorem push_universal (x : P.Point S) : P.push (P.ev x) P.universal = x :=
  P.pointOf_ev x

end Presentation

/-- A local equation object retains its declared equations and all finite membership
tables. The validation condition uses only polynomial evaluation at each input. -/
structure Domain (R : Type u) [CommRing R] where
  /-- Named ambient rank and primitive ideal. -/
  presentation : Presentation R
  /-- Arbitrary finite membership observations over the entire test universe. -/
  membership : Tables (fun _ : Σ A : CommAlgCat.{u} R, Fin presentation.rank → A => Prop)
  /-- Test the equations on each singleton observation. -/
  exactness (A : CommAlgCat.{u} R) (x : Fin presentation.rank → A) :
    membership.value ⟨A, x⟩ ↔ presentation.Holds x

namespace Domain

variable {R : Type u} [CommRing R]

/-- Read the finite membership tables of an equation carrier. -/
def read (P : Presentation R) : Domain R where
  presentation := P
  membership := Tables.read fun z => P.Holds z.2
  exactness _ _ := Iff.rfl

/-- The original equations reproduce all finite observations, including rejections. -/
theorem read_presentation (D : Domain R) : read D.presentation = D := by
  obtain ⟨P, m, h⟩ := D
  have e : (read P).membership = m := by
    apply Tables.ext
    rintro ⟨A, x⟩
    exact propext (h A x).symm
  cases e
  rfl

/-- On an actual membership table, acceptance persists along every algebra map. -/
theorem forward (D : Domain R) {A B : CommAlgCat.{u} R} (f : A →ₐ[R] B)
    (x : Fin D.presentation.rank → A) (hx : D.membership.value ⟨A, x⟩) :
    D.membership.value ⟨B, f ∘ x⟩ :=
  (D.exactness B _).mpr (D.presentation.holds_map f ((D.exactness A _).mp hx))

end Domain

end

end SHIGURE.Reconstruction.Equation
