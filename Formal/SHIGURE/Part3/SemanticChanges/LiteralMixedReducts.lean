import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedStructure
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedNames

/-! # Exact fixed reduct of the literal mixed structure

Construction 7.5 preserves the full prescribed fixed structure, including the
values of partial operations on their entire domains. The equality below uses
only the independently supplied endpoint structures and raw variable maps.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

/-- Tuple API: reindexing and then reading a literally unchanged carrier
family preserves all input coordinates, including repeated and empty contexts. -/
theorem readAssignment_mapSorts {S M : Type u} (sorts : S → M) {Y : M → Type u}
    {Γ : List S} (xs : Assignment (Y ∘ sorts) Γ) :
    readAssignment sorts (fun _ => rfl) (xs.mapSorts sorts) = xs := by
  apply Assignment.ext
  intro s v
  simp only [readAssignment_apply, Assignment.mapSorts_apply, cast_eq]

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Construction 7.5, fixed reduct: every original primitive, its full domain,
and its partial values restrict to the prescribed original fixed structure. -/
theorem shared_reduct (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B) :
    (sharedNames P Q f).val.restrict (assembleStructure f D A B H) = D := by
  apply Structure.ext (A := (sharedNames P Q f).val.restrict (assembleStructure f D A B H))
    (B := D) rfl
  · apply heq_of_eq
    funext k xs
    change D.total k (readAssignment (Y := carrier D A B) (sharedSort P Q) (shared_carrier D A B) (xs.mapSorts (sharedSort P Q))) = D.total k xs
    rw [readAssignment_mapSorts]
  · apply heq_of_eq
    funext k
    apply Set.ext
    intro xs
    change (readAssignment (Y := carrier D A B) (sharedSort P Q) (shared_carrier D A B) (xs.mapSorts (sharedSort P Q)) ∈ D.relation k) ↔ _
    rw [readAssignment_mapSorts]
  · apply heq_of_eq
    funext k
    apply Set.ext
    intro xs
    change (readAssignment (Y := carrier D A B) (sharedSort P Q) (shared_carrier D A B) (xs.mapSorts (sharedSort P Q)) ∈ D.partialDomain k) ↔ _
    rw [readAssignment_mapSorts]
  · apply Structure.partialValue_heq
    · funext k
      apply Set.ext
      intro xs
      change (readAssignment (Y := carrier D A B) (sharedSort P Q) (shared_carrier D A B) (xs.mapSorts (sharedSort P Q)) ∈ D.partialDomain k) ↔ _
      rw [readAssignment_mapSorts]
    · intro k xs hx
      change D.partialValue k ⟨readAssignment (Y := carrier D A B) (sharedSort P Q) (shared_carrier D A B) (xs.val.mapSorts (sharedSort P Q)), _⟩ = _
      congr 1
      exact Subtype.ext (readAssignment_mapSorts (Y := carrier D A B) (sharedSort P Q) xs.val)
  · apply heq_of_eq
    funext k xs
    change D.quantity k (readAssignment (Y := carrier D A B) (sharedSort P Q) (shared_carrier D A B) (xs.mapSorts (sharedSort P Q))) = D.quantity k xs
    rw [readAssignment_mapSorts]

end SHIGURE.SemanticChanges.LiteralMixed
