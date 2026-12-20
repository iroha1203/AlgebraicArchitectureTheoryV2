import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.FunctionField
import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Valuation
import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Roots

/-! # The generic point test for Example 20.11

## Implementation notes

The generic morphism has the actual rational function field as source
ring. Injectivity of the Laurent map places its image in every nonempty
open. The affine lifting equivalence would turn a lift there into a square
root of t in that field.
-/

noncomputable section
namespace SHIGURE.Query.Geometric
open CategoryTheory AlgebraicGeometry CommRingCat
open SHIGURE.Diagnostic.Numbering
universe u
variable (k : Type u) [Field k]

/-- The canonical rational point over the generic point of the target torus. -/
def generic : Spec (.of (RatFunc k)) ⟶ torus k := Spec.map (ofHom (toRational k))

/-- The image of the generic morphism specializes to every scheme point. -/
theorem generic_specializes (x : Spec (.of (RatFunc k))) (p : torus k) :
    generic k x ⤳ p := by
  apply (PrimeSpectrum.le_iff_specializes _ _).mp
  have hx : x = (⟨⊥,Ideal.isPrime_bot⟩ : PrimeSpectrum (RatFunc k)) := Subsingleton.elim _ _
  rw [hx]
  intro f hf
  change toRational k f = 0 at hf
  have hz : f = 0 := toRational_injective k (hf.trans (map_zero _).symm)
  rw [hz]
  exact Ideal.zero_mem _

/-- The generic morphism cannot lift, by the odd order of the variable. -/
theorem generic_empty : IsEmpty (Fiber (generic k) (square k)) := by
  refine ⟨fun s => ?_⟩
  let z := roots k (toRational k) (generic k) rfl s
  exact no_rational_root z.val (z.property.trans (toRational_parameter k))

/-- A nonempty open immersion contains the entire generic morphism in its image. -/
theorem generic_range {X : Scheme.{u}} (j : X ⟶ torus k) [IsOpenImmersion j]
    (x : X) : Set.range (generic k) ⊆ Set.range j := by
  rintro _ ⟨s,rfl⟩
  exact (generic_specializes k s (j x)).mem_open (IsOpenImmersion.isOpen_range j) ⟨x,rfl⟩

end SHIGURE.Query.Geometric
