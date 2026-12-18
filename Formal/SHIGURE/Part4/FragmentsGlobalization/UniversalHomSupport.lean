import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalHom
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolPair
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionPairTest

/-! # The two supported degrees of both product complexes

Proposition 13.7(4). The support lemmas use the concentration of the target line in
degree zero and the two free terms of the source.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory CategoryTheory.Limits Dyadic CochainComplex HomComplex
namespace ProductHom
variable (R : Type) [CommRing R] [Module R ℤ]

open Exhaustion Exhaustion.Equations Exhaustion.Equations.Protocol

/-- Restore the canonical integer action on the Hom complex. -/
abbrev model := (integers.mapHomologicalComplex _).obj (dual R)

/-- Only changes and relations can contribute functionals. -/
theorem outside (i : ℤ) (h : i ≠ 0) (k : i ≠ 1) : IsZero ((model R).X i) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  haveI : Subsingleton ((K R).X (-i) ⟶ ModuleCat.of R ℤ) :=
    ⟨fun _ _ => (K_zero R (-i) (by omega) (by omega)).eq_of_src _ _⟩
  exact (Cochain.toSingleEquiv (K := K R) (X := ModuleCat.of R ℤ)
    (p := -i) (n := i) (q := 0) (by omega)).injective.subsingleton

/-- The differential from the actual row system. -/
abbrev rowsMap := global (rows ℤ)

/-- All other terms of the row system are zero as well. -/
theorem absent_row (i : ℤ) (h : i ≠ 0) (k : i ≠ 1) :
    IsZero ((Protocol.Pair.complex rowsMap).X i) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  by_cases l : i < 0
  · exact absent _ _ ((ComplexShape.notMem_range_embeddingUpIntGE_iff _ _).mpr l)
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = ↑(n+2 : ℕ) := ⟨i.toNat - 2,by omega⟩
  haveI : Subsingleton ((Two.bundle rowsMap).X (n+2)) :=
    inferInstanceAs (Subsingleton PUnit.{1})
  exact (coordinates (Two.bundle rowsMap) (a := n+2) (b := ↑(n+2 : ℕ))
    (by simp)).injective.subsingleton

end ProductHom

end SHIGURE.Universal
