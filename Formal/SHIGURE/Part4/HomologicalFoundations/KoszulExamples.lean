import Formal.SHIGURE.Part4.HomologicalFoundations.KoszulTor

/-!
# One-element tests of Lemma C.3

Implementation notes. The next differential into degree one is zero, so
vanishing of the first homology detects injectivity of multiplication.
-/

namespace SHIGURE.Koszul
open CategoryTheory RingTheory.Sequence
universe u
variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R)

/-- The two-term complex of multiplication by r is exact at its first
term exactly when r is a non-zero-divisor on M (C.3). -/
theorem singleton_injective_iff (r : R) :
    Function.Injective ((koszul M [r]).d 0) ↔ IsSMulRegular M r := by
  let K := Chain.start M
  change Function.Injective (K.coneD r 0) ↔ Function.Injective (fun x : M => r • x)
  constructor
  · intro h x y hxy
    have he : K.coneD r 0 (PUnit.unit, x) = K.coneD r 0 (PUnit.unit, y) := by
      rw [Chain.coneD_zero, Chain.coneD_zero]
      exact congrArg (_ + ·) hxy
    exact congrArg Prod.snd (h he)
  · rintro h ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩ he
    rw [Chain.coneD_zero, Chain.coneD_zero, add_right_inj] at he
    exact Prod.ext rfl (h he)

/-- Unit multiplication gives an injective first differential. -/
theorem unit_injective : Function.Injective ((koszul M [(1 : R)]).d 0) := by
  rw [singleton_injective_iff]
  intro x y he
  simpa using he

/-- Zero multiplication does not on a nonzero module. -/
theorem zero_not_injective [Nontrivial M] :
    ¬Function.Injective ((koszul M [(0 : R)]).d 0) := by
  rw [singleton_injective_iff]
  obtain ⟨x, y, h⟩ := exists_pair_ne M
  exact fun hi => h (hi (by simp))

/-- For a single scalar, positive vanishing in C.3 forces regularity. -/
theorem singleton_vanish_iff (r : R) :
    Limits.IsZero ((tensorComplex M [r]).homology 1) ↔ IsSMulRegular M r := by
  constructor
  · intro h
    have he : (koszul M [r]).complex.ExactAt 1 :=
      (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
        (Limits.IsZero.of_iso h ((HomologicalComplex.homologyFunctor _ _ 1).mapIso
          (tensorIso M [r])).symm)
    rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp),
      ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at he
    dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor'] at he
    rw [Chain.complex_d _ 1, Chain.complex_d _ 0] at he
    rw [← singleton_injective_iff, injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, hz⟩ := (he x).mp hx
    rw [← hz]
    have hsub : Subsingleton ((koszul M [r]).X 2) :=
      inferInstanceAs (Subsingleton (PUnit.{u+1} × PUnit.{u+1}))
    change (koszul M [r]).d 1 z = 0
    rw [hsub.elim z 0, map_zero]
  · intro h
    exact tensor_vanish M [r] ((isWeaklyRegular_singleton_iff M r).mpr h) 0

/-- A unit satisfies the hypothesis even though it generates the whole ring. -/
theorem unit_vanish (n : ℕ) : Limits.IsZero ((tensorComplex M [(1 : R)]).homology (n+1)) :=
  tensor_vanish M [1] ((isWeaklyRegular_singleton_iff M 1).mpr
    ((singleton_injective_iff M 1).mp (unit_injective M))) n

/-- Dropping the hypothesis can leave nonzero first homology. -/
theorem zero_nonvanish [Nontrivial M] : ¬Limits.IsZero ((tensorComplex M [(0 : R)]).homology 1) :=
  fun h => zero_not_injective M ((singleton_injective_iff M 0).mpr
    ((singleton_vanish_iff M 0).mp h))

end SHIGURE.Koszul
