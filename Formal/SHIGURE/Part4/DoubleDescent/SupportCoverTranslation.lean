import Formal.SHIGURE.Part3.SemanticChanges.SetRepresentativeContextSquares
import Formal.SHIGURE.Part3.SemanticChanges.SetContextModelRestriction

/-!
# Translation and derivation support in Setting 10.1

## Implementation notes

Construction 7.5 fixes one representative. Each source patch therefore
tests the original replacement syntax and inference trees against its
paired target context. Testing the union alone could place a needed
proof leaf on another patch. The target family may omit declarations
unrelated to this interpretation, so only inclusion in the ambient
target is needed to recover ambient support.
-/

namespace SHIGURE.SupportCover

open CategoryTheory DeclarationContext SemanticChanges.SetTheory

universe u

variable {P Q : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {V : DeclarationContext Q}

/-- Setting 10.1 requires support on every patch retaining a source
declaration, including the derivations specified in Construction 7.5. -/
def Translated (cover : DeclarationCover U) (I : Interpretation P.theory Q.theory)
    (target : cover.Index → DeclarationContext Q) : Prop :=
  ∀ i, RepresentativeSupported I (cover.piece i) (target i)

namespace Translated

variable {cover : DeclarationCover U} {I : Interpretation P.theory Q.theory}
  {target : cover.Index → DeclarationContext Q} (h : Translated cover I target)

include h

/-- Recover support for the original representative on the covered context.
Each declaration supplies a patch for its entire translation and proof tree. -/
theorem ambient (inside : ∀ i, target i ≤ V) : RepresentativeSupported I U V where
  sorts s hs := inside (cover.index hs) ((h (cover.index hs)).sorts s (cover.mem_index hs))
  operations op ho := ((h (cover.index ho)).operations op (cover.mem_index ho)).trans (inside _)
  relations r hr := ((h (cover.index hr)).relations r (cover.mem_index hr)).trans (inside _)
  domains p hp := ((h (cover.index hp)).domains p (cover.mem_index hp)).trans (inside _)
  total f hf := ((h (cover.index hf)).total f (cover.mem_index hf)).trans (inside _)
  quantity q hq := ((h (cover.index hq)).quantity q (cover.mem_index hq)).trans (inside _)
  partialDefined p hp :=
    ((h (cover.index hp)).partialDefined p (cover.mem_index hp)).trans (inside _)
  definedPartial p hp :=
    ((h (cover.index hp)).definedPartial p (cover.mem_index hp)).trans (inside _)
  preserves l hl := ((h (cover.index hl)).preserves l (cover.mem_index hl)).trans (inside _)

/-- Restriction to a smaller supported pair in Construction 7.5 preserves
Setting 10.1 by intersecting both sides of each pair of contexts. -/
theorem pullback {W : DeclarationContext P} (sub : W ≤ U)
    (small : RepresentativeSupported I W V) :
    Translated (cover.pullback sub) I (fun i => inter (target i) V) := by
  intro i
  exact {
    sorts := fun s hs => ⟨(h i).sorts s hs.1, small.sorts s hs.2⟩
    operations := fun op ho => Set.subset_inter ((h i).operations op ho.1) (small.operations op ho.2)
    relations := fun r hr => Set.subset_inter ((h i).relations r hr.1) (small.relations r hr.2)
    domains := fun p hp => Set.subset_inter ((h i).domains p hp.1) (small.domains p hp.2)
    total := fun f hf => Set.subset_inter ((h i).total f hf.1) (small.total f hf.2)
    quantity := fun q hq => Set.subset_inter ((h i).quantity q hq.1) (small.quantity q hq.2)
    partialDefined := fun p hp =>
      Set.subset_inter ((h i).partialDefined p hp.1) (small.partialDefined p hp.2)
    definedPartial := fun p hp =>
      Set.subset_inter ((h i).definedPartial p hp.1) (small.definedPartial p hp.2)
    preserves := fun l hl =>
      Set.subset_inter ((h i).preserves l hl.1) (small.preserves l hl.2) }

/-- The original derivations survive on pairwise overlaps without a
separate support hypothesis for the intersection. -/
theorem overlap (i j : cover.Index) :
    RepresentativeSupported I (inter (cover.piece i) (cover.piece j))
      (inter (target i) (target j)) :=
  h.pullback (W := cover.piece j) (cover.subset j) (h j) i

/-- For each positive formula readable on a patch, local translation
selects the original translated formula with its ordered free variables. -/
theorem formula (i : cover.Index) {Γ : List P.signature.SortType} (p : Formula P.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ (cover.piece i).declarations) :
    ∃ keep : Declaration.formulaSupport (I.translation.formula p) ⊆ (target i).declarations,
      ((h i).restrictedInterpretation.translation.formula (Selected.selectFormula p hp)).castContext
        ((h i).context_map Γ ((Declaration.sorts_subset_formulaSupport p).trans hp)) =
          Selected.selectFormula (I.translation.formula p) keep := by
  have keep := (h i).formula_supported p hp
  exact ⟨keep, (h i).translation_selectFormula p hp keep⟩

/-- Every covered required Law occurs locally under its original name.
Its preservation proof is the restriction of the tree fixed in Construction 7.5. -/
theorem law (l : P.theory.LawName) (hl : Declaration.law l.val ∈ U.declarations) :
    ∃ i, ∃ k : (Selected.theory (cover.piece i)).LawName,
      RepresentativeSupported.originalLaw k = l ∧
      Declaration.derivation (I.preserves l) ⊆ (target i).declarations ∧
      (h i).restrictedInterpretation.preserves k = (h i).selectedPreserves k := by
  obtain ⟨i, hi⟩ := cover.covers hl
  let k : (Selected.theory (cover.piece i)).LawName := ⟨⟨l.val, hi⟩, l.property⟩
  exact ⟨i, k, rfl, (h i).preserves l hi, (h i).restrictedInterpretation_preserves k⟩

/-- The local interpretations constructed from the selected trees commute
with restriction of native models and all their arrows from the ambient pair. -/
theorem model_square (inside : ∀ i, target i ≤ V) (i : cover.Index) :
    (h.ambient inside).restrictedInterpretation.pullback ⋙
        Selected.modelRestriction (U := U) (V := cover.piece i) (cover.subset i) =
      Selected.modelRestriction (inside i) ⋙ (h i).restrictedInterpretation.pullback :=
  model_context_square (cover.subset i) (inside i)
    (h.ambient inside).restrictedInterpretation (h i).restrictedInterpretation
    ((h i).nested_sort_square (h.ambient inside) (cover.subset i) (inside i))
    ((h i).nested_formula_square (h.ambient inside) (cover.subset i) (inside i))

/-- On an overlap, translation of native models and arrows agrees by
either patch after restriction from the common target. -/
theorem overlap_models (inside : ∀ i, target i ≤ V) (i j : cover.Index) :
    (Selected.modelRestriction (inside i) ⋙ (h i).restrictedInterpretation.pullback) ⋙
        Selected.modelRestriction (inter_le_left (cover.piece i) (cover.piece j)) =
      (Selected.modelRestriction (inside j) ⋙ (h j).restrictedInterpretation.pullback) ⋙
        Selected.modelRestriction (inter_le_right (cover.piece i) (cover.piece j)) := by
  rw [← h.model_square inside i, ← h.model_square inside j, Functor.assoc, Functor.assoc,
    Selected.modelRestriction_comp, Selected.modelRestriction_comp]

end Translated
end SHIGURE.SupportCover
