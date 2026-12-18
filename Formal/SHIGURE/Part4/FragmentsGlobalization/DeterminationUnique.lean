import Formal.SHIGURE.Part4.FragmentsGlobalization.DeterminationNative

/-! # Uniqueness of the primitive diagram among all extensions

Proposition 13.9. Stability determines the section, then the
uniqueness part of Theorem 13.2 determines all objects and arrows.
-/

noncomputable section
namespace SHIGURE.Determination
universe u v w t r z
open CategoryTheory Opposite DeclarationContext StrictMatching Fragments Solutions
namespace Stable
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {c : DeclarationCover U} [Preorder c.Index]
  (hc : Filtered c) {a : ℕ → c.Index} (ha : Monotone a) (hs : ∀ i, ∃ n, i ≤ a n)
  (F : ℕᵒᵖ ⥤ Type v) (N : ℕ) (h : ∀ n ≥ N, Function.Bijective (step F n))
attribute [local instance] stageOrder

variable {L : Cat.{u,u+1}} (d : Readings (tower hc ha hs) (towerSets hc hs F) L)

include h in
/-- Among all global diagrams realizing a compatible solution through x,
there is exactly one. This quantifies over the entire compatible family,
so it also tests uniqueness when multiple local solutions have the same reading. -/
theorem unique (x : F.obj (op N)) :
    ∃! G : L ⥤ Native U, ∃ y : F.sections, y.val (op N) = x ∧
      ∀ n : ℕ, G ⋙ Selected.modelRestriction (c.subset (a n)) = d.read ⟨n⟩ (y.val (op n)) := by
  refine ⟨realize hc ha hs F N h d x,⟨lift F N h x,fill_self F N h x,
    realize_at hc ha hs F N h d x⟩,?_⟩
  rintro G ⟨y,hy,compat⟩
  have e : y = lift F N h x := (sections F N h).injective
    (hy.trans (fill_self F N h x).symm)
  subst y
  apply d.only (reindex hc hs F (lift F N h x)) G
  rintro ⟨n⟩
  exact compat n

end Stable

end SHIGURE.Determination
