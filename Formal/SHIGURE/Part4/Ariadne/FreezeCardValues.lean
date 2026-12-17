import Formal.SHIGURE.Part4.Ariadne.FreezeCardGenerator

/-! # The cyclic group of values in Theorem 11.23

## Implementation notes

The character on a cyclic factor of positive order `n` sends one to the class of
`1 / n`. Restricting this map to `fractions n` keeps the additive structure needed
for the duality argument. Counting representatives alone would lose this map.
-/

noncomputable section
namespace SHIGURE.Ariadne.Freeze

/-- For each finite cyclic factor in Theorem 11.23, the class of `j` corresponds
to the possible character value `j / n` modulo integers. Positivity of the order
ensures that this denominator represents every value killed by `n`. -/
def valueEquiv {n : ℕ} (hn : 0 < n) : ZMod n ≃+ fractions n := by
  have hg : n • generator n = 0 := by
    simpa only [generator_order hn] using addOrderOf_nsmul_eq_zero (generator n)
  let g : fractions n := ⟨generator n, hg⟩
  let f : ZMod n →+ fractions n := (cyclicMap n g).codRestrict _ fun x => by
    change n • cyclicMap n g x = 0
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
  refine AddEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).mpr ?_, ?_⟩
  · intro x hx
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective x
    have hz := congrArg Subtype.val hx
    change cyclicMap n g (j : ZMod n) = 0 at hz
    rw [cyclicMap_int] at hz
    change j • generator n = 0 at hz
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero, generator_order hn] at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd j n).mpr hz
  · intro x
    obtain ⟨j, _, hj⟩ := (mem_fractions hn x.val).mp x.property
    refine ⟨((j : ℤ) : ZMod n), Subtype.ext ?_⟩
    change cyclicMap n g ((j : ℤ) : ZMod n) = x.val
    rw [cyclicMap_int, natCast_zsmul]
    change j • (↑(1 / (n : ℚ) : ℚ) : AddCircle (1 : ℚ)) = x.val
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    exact hj

end SHIGURE.Ariadne.Freeze
