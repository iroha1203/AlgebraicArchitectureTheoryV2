import Formal.SHIGURE.Part1.ContextSupports

/-!
# Joint support in declaration covers (Setting 10.1)

## Implementation notes

A designated witness can use several expressions and auxiliary names,
and need not itself be a term. Record the set of declarations read in
one such requirement. Use any index type of requirements, so different
witnesses need not all occur on the same patch. Named declarations
already retain their dependencies by Definition 3.3.
-/

namespace SHIGURE.SupportCover
open DeclarationContext
universe u v
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (cover : DeclarationCover U) {J : Type v}

/-- The complete reference set of each designated requirement fits on
one patch of the given declaration cover. -/
def Together (refs : J → Set (Declaration P)) : Prop :=
  ∀ j, ∃ i, refs j ⊆ (cover.piece i).declarations

/-- The same criterion expressed by inclusion of actual dependency closures. -/
theorem together_iff (refs : J → Set (Declaration P)) :
    Together cover refs ↔ ∀ j, ∃ i, closure (refs j) ≤ cover.piece i := by
  simp only [Together, closure_le_iff]

/-- A witness requirement cannot add a new ambient declaration. -/
theorem Together.ambient {refs : J → Set (Declaration P)} (h : Together cover refs) (j : J) :
    refs j ⊆ U.declarations := by
  obtain ⟨i, hi⟩ := h j
  exact hi.trans (cover.subset i)

/-- The reference set of a witness to a positive formula: its sort and
all free inputs, the formula, and any additional recorded dependencies. -/
def witness {Γ : List P.signature.SortType} {s : P.signature.SortType}
    (p : Formula P.signature (s :: Γ)) (extra : Set (Declaration P)) : Set (Declaration P) :=
  Declaration.formulaSupport p ∪ extra

/-- The formula and its auxiliary data must be readable on the same patch. -/
theorem witness_iff {Γ : List P.signature.SortType} {s : P.signature.SortType}
    (p : Formula P.signature (s :: Γ)) (extra : Set (Declaration P)) :
    Together cover (fun _ : Unit => witness p extra) ↔
      ∃ i, Declaration.formulaContext p ≤ cover.piece i ∧ extra ⊆ (cover.piece i).declarations := by
  simp only [Together, witness, Set.union_subset_iff, Declaration.formulaContext_le_iff,
    forall_const]

end SHIGURE.SupportCover
