import Formal.SHIGURE.Part7.LocalReconstruction.PolynomialIdeals
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Equation tables on a finite projective ambient module

## Implementation notes

In Theorem 22.2a(3) the ambient module and the ideal are primitive data.
Use a functional on the dual as coordinates for a test point. This lets us
interpret the equations directly in the symmetric algebra, with no basis.
The comparison with scalar extensions of the given module uses reflexivity.
All equations and all test algebras are retained, including nonreduced tests.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveEquation

open SymmetricAlgebra

noncomputable section

/-- A coordinate algebra before equations, in the convention of Theorem 22.2a. -/
abbrev Sym (R : Type u) [CommRing R] (M : ModuleCat.{u} R) :=
  SymmetricAlgebra R (Module.Dual R M)

/-- Primitive presentation with no locally constant rank chosen as extra data. -/
structure Presentation (R : Type u) [CommRing R] where
  /-- Specified ambient module. -/
  ambient : ModuleCat.{u} R
  /-- Finiteness over the base. -/
  finite : Module.Finite R ambient
  /-- Projectivity is required on the ambient module only. -/
  projective : Module.Projective R ambient
  /-- The full ideal of equations in the ambient symmetric algebra. -/
  ideal : Ideal (Sym R ambient)

attribute [instance] Presentation.finite Presentation.projective

namespace Presentation

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] (P : Presentation R)

/-- A coordinate assignment on all linear forms. -/
abbrev Tuple (S : Type u) [CommRing S] [Algebra R S] :=
  Module.Dual R P.ambient →ₗ[R] S

/-- Acceptance requires every equation in the specified ideal to vanish. -/
def Holds (x : P.Tuple S) : Prop :=
  ∀ q ∈ P.ideal, SymmetricAlgebra.lift x q = 0

/-- Test the equation ideal against the kernel of the whole evaluation map. -/
theorem holds_iff (x : P.Tuple S) :
    P.Holds x ↔ P.ideal ≤ RingHom.ker (SymmetricAlgebra.lift x) :=
  ⟨fun h _ hp => h _ hp, fun h _ hp => h hp⟩

/-- The equation twice the unit coordinate is zero, over the projective line module. -/
def twice : Presentation ℤ where
  ambient := ModuleCat.of ℤ ℤ
  finite := inferInstanceAs (Module.Finite ℤ ℤ)
  projective := inferInstanceAs (Module.Projective ℤ ℤ)
  ideal := Ideal.span {(2 : SymmetricAlgebra ℤ (Module.Dual ℤ ℤ)) *
    ι ℤ (Module.Dual ℤ ℤ) LinearMap.id}

/-- In rank one the test agrees with the free polynomial example on every
input. The linear form used as a coordinate is the identity. -/
theorem twice_free {A : Type} [CommRing A] [Algebra ℤ A] (x : twice.Tuple A) :
    twice.Holds x ↔ Equation.Presentation.twice.Holds (fun _ => x LinearMap.id) := by
  rw [holds_iff, Equation.Presentation.holds_singleton _ (2 * MvPolynomial.X 0) rfl]
  change Ideal.span {(2 : SymmetricAlgebra ℤ (Module.Dual ℤ ℤ)) *
    ι ℤ (Module.Dual ℤ ℤ) LinearMap.id} ≤ RingHom.ker (SymmetricAlgebra.lift x) ↔ _
  rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_mul, map_ofNat]
  erw [lift_ι_apply x LinearMap.id, map_mul, map_ofNat, MvPolynomial.aeval_X]

/-- The value one is rejected over the integers and accepted modulo two.
In particular only the positive observations persist under base change. -/
theorem twice_membership :
    let x : twice.Tuple ℤ := Module.Dual.eval ℤ ℤ 1
    ¬ twice.Holds x ∧ twice.Holds ((Algebra.ofId ℤ (ZMod 2)).toLinearMap.comp x) := by
  intro x
  rw [twice_free, twice_free]
  exact Equation.Presentation.twice_membership

/-- The actual equation subfunctor at a test algebra. -/
abbrev Point (S : Type u) [CommRing S] [Algebra R S] := {x : P.Tuple S // P.Holds x}

/-- The coordinate algebra need not be finite as a module, flat, or reduced. -/
abbrev Coord := Sym R P.ambient ⧸ P.ideal

/-- Quotient projection from ambient functions. -/
def classOf : Sym R P.ambient →ₐ[R] P.Coord := Ideal.Quotient.mkₐ R P.ideal

/-- A linear form, as a function on the equation subfunctor. -/
def coord : Module.Dual R P.ambient →ₗ[R] P.Coord :=
  P.classOf.toLinearMap.comp (ι R _)

/-- Representatives determine the same class exactly modulo the given ideal. -/
theorem classOf_eq (p q : Sym R P.ambient) :
    P.classOf p = P.classOf q ↔ p - q ∈ P.ideal :=
  Ideal.Quotient.eq

/-- Every ambient test point satisfying the equations factors through the quotient. -/
def ev (x : P.Point S) : P.Coord →ₐ[R] S :=
  Ideal.Quotient.liftₐ P.ideal (SymmetricAlgebra.lift x.val) x.property

/-- The factorization computes the original ambient equation on a representative.
Simplification replaces the quotient class by its representative for evaluation. -/
@[simp] theorem ev_classOf (x : P.Point S) (p : Sym R P.ambient) :
    P.ev x (P.classOf p) = SymmetricAlgebra.lift x.val p := rfl

/-- Evaluation on a linear coordinate recovers its assigned value.
Simplification removes coordinate evaluation and returns the assigned value. -/
@[simp] theorem ev_coord (x : P.Point S) (l : Module.Dual R P.ambient) :
    P.ev x (P.coord l) = x.val l := lift_ι_apply x.val l

/-- Substitution for the linear variables determines the entire algebra map. -/
theorem hom_ext {f g : P.Coord →ₐ[R] S}
    (h : ∀ l, f (P.coord l) = g (P.coord l)) : f = g := by
  apply Ideal.Quotient.algHom_ext R
  exact SymmetricAlgebra.algHom_ext (LinearMap.ext h)

/-- The quotient relation holds on the assignment obtained from any algebra map. -/
def pointOf (f : P.Coord →ₐ[R] S) : P.Point S :=
  ⟨f.toLinearMap.comp P.coord, by
    have e : SymmetricAlgebra.lift (f.toLinearMap.comp P.coord) = f.comp P.classOf := by
      apply SymmetricAlgebra.algHom_ext
      rw [lift_comp_ι]
      rfl
    intro q hq
    rw [e, AlgHom.comp_apply, show P.classOf q = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hq,
      map_zero]⟩

/-- An equation point is recovered with all its coordinates.
Simplification cancels both conversions and leaves the input point. -/
@[simp] theorem pointOf_ev (x : P.Point S) : P.pointOf (P.ev x) = x :=
  Subtype.ext (LinearMap.ext (P.ev_coord x))

/-- Factoring the recovered assignment returns the given homomorphism.
Simplification cancels both conversions and leaves the given homomorphism. -/
@[simp] theorem ev_pointOf (f : P.Coord →ₐ[R] S) : P.ev (P.pointOf f) = f :=
  P.hom_ext (P.ev_coord _)

/-- The representing equivalence at each algebra. -/
def pointEquiv (S : Type u) [CommRing S] [Algebra R S] : P.Point S ≃ (P.Coord →ₐ[R] S) where
  toFun := P.ev
  invFun := P.pointOf
  left_inv := P.pointOf_ev
  right_inv := P.ev_pointOf

/-- Extension along a test map, with every equation preserved. -/
def push (f : S →ₐ[R] T) (x : P.Point S) : P.Point T := P.pointOf (f.comp (P.ev x))

/-- The transported tuple is postcomposition by the test map. -/
theorem push_val (f : S →ₐ[R] T) (x : P.Point S) :
    (P.push f x).val = f.toLinearMap.comp x.val := by
  ext l
  exact congrArg f (P.ev_coord x l)

/-- The representing equivalence is natural. -/
theorem ev_push (f : S →ₐ[R] T) (x : P.Point S) :
    P.ev (P.push f x) = f.comp (P.ev x) := P.ev_pointOf _

/-- The solution over the whole quotient, including all nilpotent coordinates. -/
def universal : P.Point P.Coord := P.pointOf (AlgHom.id R _)

/-- Its value is the quotient class of each linear form. -/
theorem universal_val : P.universal.val = P.coord := rfl

/-- The universal tuple fixes every class.
Simplification removes evaluation at the universal point and leaves the algebra identity. -/
@[simp] theorem ev_universal : P.ev P.universal = AlgHom.id R _ := P.ev_pointOf _

/-- Every solution is obtained by the corresponding substitution. -/
theorem push_universal (x : P.Point S) : P.push (P.ev x) P.universal = x := by
  rw [push, P.ev_universal]
  exact P.pointOf_ev x

end Presentation

/-- Membership tables store all finite tests of acceptance and rejection. -/
structure Domain (R : Type u) [CommRing R] where
  /-- The original projective module and its equations. -/
  presentation : Presentation R
  /-- Compatible finite data for all tests. -/
  membership : Tables (fun _ : Σ A : CommAlgCat.{u} R, presentation.Tuple A => Prop)
  /-- The singleton reading agrees with evaluation of the entire ideal. -/
  exactness (A : CommAlgCat.{u} R) (x : presentation.Tuple A) :
    membership.value ⟨A, x⟩ ↔ presentation.Holds x

namespace Domain

variable {R : Type u} [CommRing R]

/-- Read the table from the primitive data. -/
def read (P : Presentation R) : Domain R where
  presentation := P
  membership := Tables.read fun z => P.Holds z.2
  exactness _ _ := Iff.rfl

/-- Every finite membership observation is recovered exactly. -/
theorem read_presentation (D : Domain R) : read D.presentation = D := by
  obtain ⟨P, m, h⟩ := D
  have e : (read P).membership = m := by
    apply Tables.ext
    rintro ⟨A, x⟩
    exact propext (h A x).symm
  cases e
  rfl

/-- Transport of positive observations is forced by the algebra maps. -/
theorem forward (D : Domain R) {A B : CommAlgCat.{u} R} (f : A →ₐ[R] B)
    (x : D.presentation.Tuple A) (hx : D.membership.value ⟨A, x⟩) :
    D.membership.value ⟨B, f.toLinearMap.comp x⟩ := by
  let a : D.presentation.Point A := ⟨x, (D.exactness A x).mp hx⟩
  rw [← show (D.presentation.push f a).val = f.toLinearMap.comp x from
    D.presentation.push_val f a]
  exact (D.exactness B _).mpr (D.presentation.push f a).property

end Domain

end

end SHIGURE.Reconstruction.ProjectiveEquation
