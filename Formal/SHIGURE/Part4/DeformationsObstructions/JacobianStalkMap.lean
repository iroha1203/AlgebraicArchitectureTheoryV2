import Formal.SHIGURE.Part4.DeformationsObstructions.JacobianStalkRelations
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularQuotientMap

/-!
# The linear map onto the cotangent space in Theorem 12.4

## Implementation notes

Use a surjection from the polynomial local ring. This allows any isomorphic
model of the chart stalk and keeps its actual maximal ideal and residue field.
-/

noncomputable section
namespace SHIGURE.FirstOrder
open MvPolynomial RationalPoint IsLocalRing
variable {k ι : Type*} [Field k] (x : ι → k)

/-- Ambient local ring at the given rational point. -/
abbrev Ambient := Localization.AtPrime (pointIdeal x)

/-- The localized point ideal is the maximal ideal. -/
theorem map_point : localIdeal x (pointIdeal x) = maximalIdeal (Ambient x) :=
  IsLocalization.AtPrime.map_eq_maximalIdeal _ _

variable {S : Type*} [CommRing S] [IsLocalRing S] [Algebra k S]
  [Algebra (Ambient x) S] [IsScalarTower k (Ambient x) S]
  (hs : Function.Surjective (algebraMap (Ambient x) S)) [Fintype ι]

/-- The class of the shifted linear polynomial in the cotangent space of the chart. -/
def toFiber : (ι → k) →ₗ[k] CotangentSpace S :=
  let l := (IsScalarTower.toAlgHom k (Ambient x) S).toLinearMap.comp
    ((IsScalarTower.toAlgHom k (MvPolynomial ι k) (Ambient x)).toLinearMap.comp (linearPart x))
  (Ideal.toCotangent _ |>.restrictScalars k).comp (l.codRestrict
    ((maximalIdeal S).restrictScalars k) fun v => by
      change algebraMap (Ambient x) S _ ∈ maximalIdeal S
      rw [← Ideal.mem_comap, comap_maximal _ hs, ← map_point x]
      exact Ideal.mem_map_of_mem _ (linearPart_mem x v))

/-- All relations in the cotangent space are rows of the chosen equations
or their linear combinations. -/
theorem ker_toFiber {J : Type*} (f : J → MvPolynomial ι k)
    (hf : ∀ i, aeval x (f i) = 0)
    (he : localIdeal x (Ideal.span (Set.range f)) = RingHom.ker (algebraMap (Ambient x) S)) :
    LinearMap.ker (toFiber x hs) = rows x f := by
  ext v
  rw [LinearMap.mem_ker]
  change (maximalIdeal S).toCotangent _ = 0 ↔ _
  rw [Ideal.toCotangent_eq_zero]
  change algebraMap (Ambient x) S (algebraMap _ (Ambient x) (linearPart x v)) ∈ _ ↔ _
  rw [← Ideal.mem_comap, ← map_maximal _ hs, ← Ideal.map_pow,
    Ideal.comap_map_of_surjective' _ hs, ← he, ← map_point x, sup_comm,
    ← Ideal.map_pow, ← Ideal.map_sup]
  exact linearPart_local_iff x f hf v

end SHIGURE.FirstOrder
