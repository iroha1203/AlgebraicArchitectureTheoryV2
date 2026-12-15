import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.KrullDimension.Regular

/-!
# Lifting cotangent bases with a prescribed representative (C.2)

To pass to a quotient by a chosen parameter, retain that element itself
when lifting its cotangent class. Nakayama then gives generators of the
maximal ideal, one of which vanishes in the quotient.
-/

namespace SHIGURE.RationalPoint
open IsLocalRing
variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- For the dimension induction in C.2, a nonzero class modulo the square
of the maximal ideal extends to a cotangent basis. Noetherianity gives
finite dimensionality and allows Nakayama's lemma for the lifted family. -/
theorem generators_of_parameter {x : R} (hx : x ∈ maximalIdeal R)
    (hn : x ∉ maximalIdeal R ^ 2) :
    ∃ s : Finset R, x ∈ s ∧
      s.card ≤ Module.finrank (ResidueField R) (CotangentSpace R) ∧
      Ideal.span (s : Set R) = maximalIdeal R := by
  classical
  let y : maximalIdeal R := ⟨x, hx⟩
  let v : CotangentSpace R := (maximalIdeal R).toCotangent y
  have h : LinearIndepOn (ResidueField R) id {v} := by
    apply LinearIndepOn.singleton
    exact ((maximalIdeal R).toCotangent_eq_zero y).not.mpr hn
  let t := h.extend (Set.subset_univ _)
  let b : Module.Basis t (ResidueField R) (CotangentSpace R) := Module.Basis.extend h
  let i : t := ⟨v, Module.Basis.subset_extend h (Set.mem_singleton v)⟩
  have hi : b i = v := Module.Basis.extend_apply_self h i
  let f : t → maximalIdeal R := fun j =>
    if j = i then y else Function.surjInv (maximalIdeal R).toCotangent_surjective (b j)
  have hf : (maximalIdeal R).toCotangent ∘ f = ⇑b := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [Function.comp_apply, f]
      exact hi.symm
    · simp only [Function.comp_apply, f, if_neg hj, Function.surjInv_eq]
  have hspan : Submodule.span R (Set.range f) = ⊤ := by
    apply CotangentSpace.span_image_eq_top_iff.mp
    rw [← Set.range_comp, hf, b.span_eq]
  letI : Fintype t := FiniteDimensional.fintypeBasisIndex b
  refine ⟨Finset.univ.image ((maximalIdeal R).subtype ∘ f), ?_, ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
    simp [f, y]
  · rw [Module.finrank_eq_card_basis b]
    exact Finset.card_image_le.trans (le_of_eq Finset.card_univ)
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_comp,
      ← Ideal.submodule_span_eq, Submodule.span_image, hspan, Submodule.map_subtype_top]

end SHIGURE.RationalPoint
