import Formal.SHIGURE.Part4.FragmentsGlobalization.CoefficientSequence
import Formal.SHIGURE.Part4.FragmentsGlobalization.CoefficientTransport

/-! # The short exact sequence of complexes of Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Coefficient
universe u v w t r z
open CategoryTheory HomologicalComplex Exhaustion Protocol
open Alternating

/-- In all unused degrees every object is zero. -/
theorem trivial_term (S : ShortComplex (ModuleCat.{0} ℤ))
    [Subsingleton S.X₁] [Subsingleton S.X₂] [Subsingleton S.X₃] : S.ShortExact where
  mono_f := (ModuleCat.mono_iff_injective _).mpr (fun _ _ _ => Subsingleton.elim _ _)
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (fun _ => ⟨0,Subsingleton.elim _ _⟩)
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
    (fun _ => ⟨fun _ => ⟨0,Subsingleton.elim _ _⟩,fun _ => Subsingleton.elim _ _⟩)

/-- The coefficient sequence is exact as a sequence of cochain complexes. -/
theorem short_exact : sequence.ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  by_cases hi : i = 0
  · subst i
    exact transport (term 0) (Pair.source _) (Pair.source _) (Pair.source _)
      (source_map diagonal) (source_map gap)
  by_cases hj : i = 1
  · subst i
    exact transport (term 1) (Pair.target _) (Pair.target _) (Pair.target _)
      (target_map diagonal) (target_map gap)
  haveI : Subsingleton (term i).X₁ := outside ℤ hi hj
  haveI : Subsingleton (term i).X₂ := outside Local hi hj
  haveI : Subsingleton (term i).X₃ := outside (away 6) hi hj
  exact trivial_term (term i)

/-- The actual connecting morphism, starting at overlap cohomology. -/
def connecting : (D (away 6)).homology 0 ⟶ (D ℤ).homology 1 :=
  short_exact.δ 0 1 rfl

end SHIGURE.Coefficient
