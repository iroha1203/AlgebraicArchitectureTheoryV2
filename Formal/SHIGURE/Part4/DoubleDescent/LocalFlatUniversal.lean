import Formal.SHIGURE.Part4.DoubleDescent.LocalFlatData

/-! # Universal injectivity after a faithfully flat change in Definition 10.7

## Implementation notes

To reflect the universal condition, fix an arbitrary test algebra and
extend the faithfully flat map to that algebra. The common coefficient
ring now has two actions. Use the right action only for the test of
the original local inclusion. Compare both paths to extension along
the composite using the natural scalar tower of Part II.
-/

noncomputable section
namespace SHIGURE.LocalFlat
open TensorRealization TensorProduct
universe u
variable {k : Type u} [CommRing k] {M N : Type u}
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  (R : Type u) [CommRing R] [Algebra k R] (f : M →ₗ[k] N)

/-- Testing after two changes is equivalent to testing after the composite. -/
theorem tower (S : Type u) [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S] :
    Function.Injective ((f.baseChange R).baseChange S) ↔
      Function.Injective (f.baseChange S) := by
  let e := scalarTower (k := k) (R := R) (S := S) (M := M)
  let d := scalarTower (k := k) (R := R) (S := S) (M := N)
  have h (x) : d (((f.baseChange R).baseChange S) x) = f.baseChange S (e x) :=
    LinearMap.congr_fun (scalarTower_natural (R := R) (S := S) f) x
  constructor
  · intro hi x y hxy
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [← h, ← h] at hxy
    exact congrArg e (hi (d.injective hxy))
  · intro hi x y hxy
    apply e.injective
    apply hi
    rw [← h, ← h, hxy]

/-- The universal condition of Part II is preserved by arbitrary coefficient change. -/
theorem universal (h : UniversallyInjective f) : UniversallyInjective (f.baseChange R) := by
  intro S _ _
  letI : Algebra k S := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
  letI : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq' rfl
  exact (tower R f S).mpr (h S)

/-- Faithfully flat reflection still holds after every change of coefficients. -/
theorem universal_iff [Module.FaithfullyFlat k R] :
    UniversallyInjective (f.baseChange R) ↔ UniversallyInjective f := by
  refine ⟨fun h => ?_, universal R f⟩
  intro S _ _
  apply (detect (S ⊗[k] R) (f.baseChange S)).1.mp
  apply (tower S f (S ⊗[k] R)).mpr
  letI : Algebra R (S ⊗[k] R) := Algebra.TensorProduct.rightAlgebra
  exact (tower R f (S ⊗[k] R)).mp (h _)

end SHIGURE.LocalFlat
