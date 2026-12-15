import Formal.SHIGURE.Part4.HomologicalFoundations.TorLow
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Cokernel description of a tensor kernel (Appendix C.8, Proposition C.10)

Implementation notes. This comparison holds for any short exact sequence.
We use the literal quotient by the range of the induced map in Tor. Its
representative formula fixes the naturality square without choosing splittings.
-/

noncomputable section
namespace SHIGURE.Intersection
open CategoryTheory MonoidalCategory SHIGURE.DerivedTensor

universe u
variable {R : Type u} [CommRing R] (X : ModuleCat.{u} R)
  {L T : ShortComplex (ModuleCat.{u} R)}

/-- C.10, the cokernel in degree one for a coefficient sequence L. -/
abbrev Coker (L : ShortComplex (ModuleCat.{u} R)) :=
  tor X L.X₃ 1 ⧸ LinearMap.range (torMap X L.g 1).hom

/-- The tensor kernel through which the connecting map factors. -/
abbrev Kernel (L : ShortComplex (ModuleCat.{u} R)) :=
  LinearMap.ker ((tensorLeft X).map L.f).hom

/-- C.10, the cokernel maps isomorphically onto the kernel. -/
def cokerEquiv (h : L.ShortExact) : Coker X L ≃ₗ[R] Kernel X L :=
  (Submodule.quotEquivOfEq _ _ (LinearMap.exact_iff.mp (exact_to_connecting X h)).symm).trans
    ((connecting X h).hom.quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp (exact_connecting X h)).symm))

/-- Evaluation on a representative recovers the actual connecting homomorphism. -/
theorem cokerEquiv_mk (h : L.ShortExact) (z : tor X L.X₃ 1) :
    (cokerEquiv X h (Submodule.Quotient.mk z)).val = (connecting X h).hom z := rfl

/-- Coefficient morphisms induce the usual map between cokernels. -/
def cokerMap (f : L ⟶ T) : Coker X L →ₗ[R] Coker X T :=
  Submodule.mapQ _ _ (torMap X f.τ₃ 1).hom (by
    rintro _ ⟨z, rfl⟩
    refine ⟨(torMap X f.τ₂ 1).hom z, ?_⟩
    change (torMap X f.τ₂ 1 ≫ torMap X T.g 1).hom z =
      (torMap X L.g 1 ≫ torMap X f.τ₃ 1).hom z
    rw [torMap, torMap, torMap, torMap, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, f.comm₂₃])

/-- C.10, naturality as an equality inside the target tensor product. -/
theorem cokerEquiv_natural (f : L ⟶ T) (h : L.ShortExact) (h' : T.ShortExact)
    (z : Coker X L) :
    (cokerEquiv X h' (cokerMap X f z)).val =
      ((tensorLeft X).map f.τ₁).hom (cokerEquiv X h z).val := by
  obtain ⟨x, rfl⟩ := (LinearMap.range (torMap X L.g 1).hom).mkQ_surjective z
  change (torMap X f.τ₃ 1 ≫ connecting X h').hom x =
    (connecting X h ≫ (tensorLeft X).map f.τ₁).hom x
  rw [connecting_natural X f h h']

end SHIGURE.Intersection
