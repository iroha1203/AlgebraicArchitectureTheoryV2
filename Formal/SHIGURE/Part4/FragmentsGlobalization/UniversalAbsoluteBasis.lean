import Mathlib.RingTheory.Extension.Cotangent.Basic

/-! # Absolute differentials in arbitrary polynomial coordinates

Basis API for Proposition 13.7(4) and Appendix C.1. An algebra
isomorphism with a polynomial algebra supplies the presentation.
Its kernel vanishes, so no independent freeness hypothesis is needed.

## Implementation notes

The variables of the absolute polynomial presentation are the changes.
They need not share the algebra structure of the parameter ring even
when their indexing types agree. Transport the actual differentials
along the presentation isomorphism to distinguish these maps.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open Algebra KaehlerDifferential
variable {k U ι : Type u} [CommRing k] [CommRing U] [Algebra k U]
  (e : MvPolynomial ι k ≃ₐ[k] U)

/-- Use the actual isomorphism as the presentation. -/
abbrev generators := Generators.ofAlgHom e.toAlgHom e.surjective

/-- An isomorphism of polynomial algebras has no conormal relations. -/
theorem relation_zero (z : (generators e).toExtension.Cotangent) : z = 0 := by
  obtain ⟨x,rfl⟩ := Extension.Cotangent.mk_surjective z
  have hx := x.property
  have he : (generators e).toExtension.ker = RingHom.ker e.toAlgHom.toRingHom :=
    Generators.ker_ofAlgHom _ _
  have h : e x.val = 0 := he.le hx
  have a : x = 0 := Subtype.ext (e.injective (h.trans (map_zero e).symm))
  rw [a,map_zero]

/-- Differential forms on a polynomial algebra carry the presentation basis. -/
def toAbsolute : (generators e).toExtension.CotangentSpace ≃ₗ[U] Ω[U⁄k] := by
  let H := (generators e).toExtension
  refine LinearEquiv.ofBijective H.toKaehler ⟨?_,H.toKaehler_surjective⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨z,rfl⟩ := (H.exact_cotangentComplex_toKaehler x).mp hx
  rw [relation_zero e z,map_zero]

/-- Transport the entire basis of absolute differentials. -/
def absoluteBasis := (generators e).cotangentSpaceBasis.map (toAbsolute e)

/-- The basis retains the precise image of each named variable. -/
theorem absoluteBasis_apply (i : ι) :
    absoluteBasis e i = D k U (e (MvPolynomial.X i)) :=
  (generators e).toKaehler_cotangentSpaceBasis i

end SHIGURE.Universal
