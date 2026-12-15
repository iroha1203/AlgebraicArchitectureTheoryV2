import Formal.SHIGURE.Part4.HomologicalFoundations.SquareKernel
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Ambient lifts and descent in Theorem 12.2

Implementation notes. The polynomial presentation supplies the initial lift
by evaluation on generators. Descent uses just the presentation surjection
and its kernel, so it applies to any extension presenting the algebra. Using
the given surjection avoids transporting lifts through a second quotient.
-/

noncomputable section
namespace SHIGURE.SquareZero
open Algebra Algebra.Extension
universe u
variable {k R A : Type u} [CommRing k] [CommRing A] [CommRing R]
  [Algebra k R] [Algebra k A] [Algebra A R]
  {E : Extension.{u} k R} {P : Extension.{u} k A}

section
variable [IsScalarTower k A R] {ι : Type u}

/-- The initial ambient lift of Theorem 12.2 uses the section of the reduction
map separately on each variable of the polynomial presentation. -/
def ambient (S : Generators k A ι) (E : Extension.{u} k R) : S.toExtension.Hom E := by
  let v := fun i => E.σ (algebraMap A R (S.val i))
  refine ⟨(MvPolynomial.aeval (R := k) v).toRingHom,
    fun x => (MvPolynomial.aeval (R := k) v).commutes x, ?_⟩
  intro x
  suffices (IsScalarTower.toAlgHom k E.Ring R).comp (MvPolynomial.aeval v) =
      (IsScalarTower.toAlgHom k A R).comp (IsScalarTower.toAlgHom k S.Ring A) from
    DFunLike.congr_fun this x
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, S.algebraMap_apply,
    MvPolynomial.aeval_X, v, E.algebraMap_σ]

/-- Formula on variables for the ambient lift of Theorem 12.2. -/
theorem ambient_X (S : Generators k A ι) (E : Extension.{u} k R) (i : ι) :
    (ambient S E).toAlgHom (MvPolynomial.X i) = E.σ (algebraMap A R (S.val i)) :=
  MvPolynomial.aeval_X (R := k) (fun j => E.σ (algebraMap A R (S.val j))) i

end

/-- In Theorem 12.2 the square-zero hypothesis turns a zero residual map
into vanishing on the entire relation ideal before passing to classes. -/
theorem ker_le_of_residual_zero (h : E.ker ^ 2 = ⊥) (f : P.Hom E)
    (hf : Cotangent.map f = 0) : P.ker ≤ RingHom.ker f.toRingHom := by
  intro x hx
  have he := congrArg (includeCoeff h)
    (DFunLike.congr_fun hf (Cotangent.mk (P := P) ⟨x, hx⟩))
  rw [Cotangent.map_mk, includeCoeff_mk, LinearMap.zero_apply, map_zero] at he
  exact he

/-- A corrected ambient lift with zero residual factors through the algebra
and still reduces to the prescribed point in Theorem 12.2. -/
def descend (h : E.ker ^ 2 = ⊥) (f : P.Hom E) (hf : Cotangent.map f = 0) : Lift A E := by
  let q := IsScalarTower.toAlgHom k P.Ring A
  refine ⟨AlgHom.liftOfSurjective q P.algebraMap_surjective f.toAlgHom
    (ker_le_of_residual_zero h f hf), ?_⟩
  intro a
  obtain ⟨x, rfl⟩ := P.algebraMap_surjective a
  exact (congrArg (algebraMap E.Ring R) (AlgHom.liftOfSurjective_apply q
    P.algebraMap_surjective f.toAlgHom (ker_le_of_residual_zero h f hf) x)).trans
      (f.algebraMap_toRingHom x)

/-- Representative formula for the descended point in Theorem 12.2. -/
theorem descend_apply (h : E.ker ^ 2 = ⊥) (f : P.Hom E) (hf : Cotangent.map f = 0)
    (x : P.Ring) : (descend h f hf).val (algebraMap P.Ring A x) = f.toAlgHom x :=
  AlgHom.liftOfSurjective_apply (IsScalarTower.toAlgHom k P.Ring A)
    P.algebraMap_surjective f.toAlgHom (ker_le_of_residual_zero h f hf) x

/-- The converse direction of Theorem 12.2 uses the composite of a scheme
point lift and the presentation surjection as the ambient lift. -/
def induced (P : Extension.{u} k A) (g : Lift A E) : P.Hom E where
  toRingHom := (g.val.comp (IsScalarTower.toAlgHom k P.Ring A)).toRingHom
  toRingHom_algebraMap x := (g.val.comp (IsScalarTower.toAlgHom k P.Ring A)).commutes x
  algebraMap_toRingHom x := g.property (algebraMap P.Ring A x)

/-- Every scheme point lift in Theorem 12.2 gives a zero residual, since
each relation vanishes already under the presentation surjection. -/
theorem induced_zero (P : Extension.{u} k A) (g : Lift A E) :
    Cotangent.map (induced P g) = 0 := by
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := Cotangent.mk_surjective z
  rw [Cotangent.map_mk, LinearMap.zero_apply, ← map_zero (Cotangent.mk (P := E))]
  apply congrArg (Cotangent.mk (P := E))
  apply Subtype.ext
  change g.val (algebraMap P.Ring A x) = 0
  rw [show algebraMap P.Ring A x = 0 from x.property, map_zero]

end SHIGURE.SquareZero
