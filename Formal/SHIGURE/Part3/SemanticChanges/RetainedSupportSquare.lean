import Formal.SHIGURE.Part3.SemanticChanges.OriginalSupportReflection

/-! # Restricting a commuting square to the original support

## Implementation notes

Reflect the entire functor equality only after removing all four
support proofs. This keeps the first support fixed at each stage.
-/

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

open CategoryTheory

/-- Theorem 7.6. A commuting square that respects the original
admission predicates acts on all arrows of their full subcategories. -/
theorem supportRestriction_square {A B C D : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D]
    (P : ObjectProperty A) (Q : ObjectProperty B) (R : ObjectProperty C) (S : ObjectProperty D)
    (L : A ⥤ B) (M : B ⥤ D) (N : A ⥤ C) (K : C ⥤ D)
    (l : P.FullSubcategory ⥤ Q.FullSubcategory) (m : Q.FullSubcategory ⥤ S.FullSubcategory)
    (n : P.FullSubcategory ⥤ R.FullSubcategory) (k : R.FullSubcategory ⥤ S.FullSubcategory)
    (hl : l ⋙ Q.ι = P.ι ⋙ L) (hm : m ⋙ S.ι = Q.ι ⋙ M)
    (hn : n ⋙ R.ι = P.ι ⋙ N) (hk : k ⋙ S.ι = R.ι ⋙ K)
    (h : L ⋙ M = N ⋙ K) : l ⋙ m = n ⋙ k := by
  apply supportFunctor_ext S
  rw [Functor.assoc, hm, ← Functor.assoc, hl, Functor.assoc, h,
    Functor.assoc n, hk, ← Functor.assoc n, hn, Functor.assoc]

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
