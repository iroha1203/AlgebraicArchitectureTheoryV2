import Formal.SHIGURE.Part4.DeformationsObstructions.AxesPoint

/-!
# A two-term model for the self-intersection in Example 12.10

Implementation notes. Compute on the singleton Koszul resolution. Its
term in degree one has a redundant zero summand from the mapping cone.
-/

noncomputable section
namespace SHIGURE.LawIntersection.Axes
open Polynomial CategoryTheory DerivedTensor Koszul RingTheory.Sequence

universe u
variable (k : Type u) [Field k]

/-- Multiplication by t is injective before tensoring. -/
theorem regular : IsWeaklyRegular k[X] [(X : k[X])] := by
  rw [isWeaklyRegular_singleton_iff]
  exact fun _ _ h => mul_left_cancel₀ X_ne_zero h

/-- The singleton complex after tensoring with the second copy of the residue field. -/
abbrev reduced := (koszul (factor (origin k)) [(X : k[X])]).complex

/-- Its zeroth term is the residue field as a module over k[t]. -/
def bottom : (reduced k).X 0 ≅ factor (origin k) := Iso.refl _

/-- Its first term is also the residue field. -/
def topTerm : (reduced k).X 1 ≅ factor (origin k) :=
  (LinearEquiv.uniqueProd (R := k[X]) (M₂ := PUnit.{u+1})
    (M := factor (origin k))).toModuleIso

/-- In degree two and above both summands are zero. -/
theorem higher (n : ℕ) : Limits.IsZero ((reduced k).X (n+2)) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact inferInstanceAs (Subsingleton (PUnit.{u+1} × PUnit.{u+1}))

/-- The differential t becomes zero on the residue field. -/
theorem differential : (reduced k).d 1 0 = 0 := by
  rw [reduced, Chain.complex_d _ 0]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨a, b⟩
  change k[X] ⧸ origin k at b
  change (0 : k[X] ⧸ origin k) + (X : k[X]) • (b : k[X] ⧸ origin k) = 0
  have h : Ideal.Quotient.mk (origin k) X = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, origin_eq, Ideal.mem_span_singleton]
  change 0 + Ideal.Quotient.mk (origin k) X * b = 0
  rw [h, zero_mul, zero_add]

end SHIGURE.LawIntersection.Axes
