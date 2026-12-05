import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedHTerms
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedHCarrierMaps
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedStructure

/-! # The actual mixed H terms evaluate the independent raw carrier maps

Evaluation is forward on a specified source value: H can be noninjective.
No reflection of values, domains or relations is used.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Applying the actual H term transports every original evaluated value by the raw completed map. -/
theorem applyH_evaluates (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    {Γ : List (SortName P Q)} (s : P.theory.signature.SortType)
    (term : Term (signature P Q f) Γ (leftSort P Q s))
    (xs : Assignment (carrier D A B) Γ) (y : A.model.obj.carrier s)
    (evaluates : term.Evaluates (assembleStructure f D A B H) xs
      (cast (left_carrier D A B s).symm y)) :
    (applyH f s term).Evaluates (assembleStructure f D A B H) xs
      (cast (right_carrier D A B _).symm (completeMaps f D A B H s y)) := by
  classical
  by_cases fixed : s ∈ Set.range P.names.val.onSort
  · obtain ⟨k, rfl⟩ := fixed
    rw [applyH_fixed, completeMaps_fixed]
    have result := (castResult_evaluates (fixed_sort_eq f _ (Set.mem_range_self k)) term
      (assembleStructure f D A B H) xs (cast (left_carrier D A B _).symm y)).mpr evaluates
    simpa only [cast_cast] using result
  · let v : VariableSort P := ⟨s, fixed⟩
    rw [applyH_variable f v, completeMaps_variable f D A B H v]
    refine (Term.evaluates_app_iff _ _ _ _ _).mpr
      ⟨Assignment.cons (cast (left_carrier D A B s).symm y) Assignment.empty, ?_, ?_⟩
    · intro t pos
      cases pos with
      | here => exact evaluates
      | there pos => nomatch pos
    · apply ((assembleStructure f D A B H).graph_total_iff _ _ _).mpr
      change mapValue f D A B H v (cast (left_carrier D A B s).symm y) = _
      simp only [mapValue, cast_cast, cast_eq]

end SHIGURE.SemanticChanges.LiteralMixed
