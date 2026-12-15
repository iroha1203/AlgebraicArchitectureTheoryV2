import Formal.SHIGURE.Part4.DeformationsObstructions.QuotTorModel
import Formal.SHIGURE.Part4.HomologicalFoundations.TorExamples

/-!
# Two classical comparisons over the integers (Theorem 12.9)

Implementation notes. Transfer the computation of the connecting map
for reduction modulo two in Appendix C.3 along quotient isomorphisms.
-/

noncomputable section
namespace SHIGURE.LawIntersection
open CategoryTheory DerivedTensor

/-- Identify a quotient by a kernel with the target of a surjection. -/
private def byKernel {A : Type} [CommRing A] (f : ℤ →ₐ[ℤ] A)
    (hf : Function.Surjective f) : factor (RingHom.ker f) ≅ ModuleCat.of ℤ A :=
  (Ideal.quotientKerAlgEquivOfSurjective hf).toLinearEquiv.toModuleIso

/-- Reduction modulo two viewed as an algebra map. -/
private def reduce : ℤ →ₐ[ℤ] ZMod 2 := Algebra.ofId _ _

/-- The kernel of reduction modulo two as a residual ideal. -/
def even : Ideal ℤ := RingHom.ker reduce

/-- Self-intersection of the closed point over two has extra homology. -/
theorem even_self : ¬ QuasiIso (comparison even even) := by
  intro h
  have e : factor even ≅ ModuleCat.of ℤ (ZMod 2) :=
    byKernel reduce (ZMod.intCast_surjective (n := 2))
  let F := Tor' (ModuleCat.{0} ℤ) 1
  let i : tor (factor even) (factor even) 1 ≅
      tor (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ (ZMod 2)) 1 :=
    (F.obj (factor even)).mapIso e ≪≫ (F.mapIso e).app _
  have hz := i.isZero_iff.mp ((comparison_iff even even).mp h 0)
  exact connecting_modTwo_ne_zero (hz.eq_of_src _ _)

/-- Imposing the second ideal zero gives a quasi-isomorphism instead. -/
theorem even_zero : QuasiIso (comparison even (⊥ : Ideal ℤ)) := by
  apply (comparison_iff _ _).mpr
  intro n
  have e : factor (⊥ : Ideal ℤ) ≅ ModuleCat.of ℤ ℤ := by
    simpa using byKernel (AlgHom.id ℤ ℤ) Function.surjective_id
  letI : Module.Flat ℤ (ModuleCat.of ℤ ℤ) := inferInstanceAs (Module.Flat ℤ ℤ)
  exact Limits.IsZero.of_iso (tor_flat (factor even) (ModuleCat.of ℤ ℤ) n)
    (((Tor' (ModuleCat.{0} ℤ) (n+1)).obj (factor even)).mapIso e)

end SHIGURE.LawIntersection
