import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedTotal

/-! # Recognizing prescribed endpoint comparisons in a fixed fiber

## Implementation notes

Theorem 7.6 starts with the two theory isomorphisms and the two state
isomorphisms. Keep the endpoint maps prescribed throughout the existence
and uniqueness argument. In particular the candidate need not yet be a
square, and the two changes need not be invertible.
-/

universe j h u v

namespace SHIGURE.PolynomialRealizations.FixedShared

open CategoryTheory SemanticChanges NativeFixedReduct

/-- Theorem 7.6. The theory equation and the transported state equation
with both compositors, together with the two shared identities of
Construction 7.5, characterize a unique comparison with these endpoints. -/
theorem fixedComparison_iff {J : Type j} [Category.{h} J]
    {F : TheorySemantics.{j,h,u,v} J} {D : Type*} [Category* D]
    (p : TotalCategory F ⥤ D) (d : D) (A B : ChangeGroupoid (p.Fiber d))
    (c : TotalComparisonData F A.of.left.val A.of.right.val B.of.left.val B.of.right.val) :
    (∃! e : A ⟶ B, e.iso.hom.left.val = c.source.toHom ∧
      e.iso.hom.right.val = c.target.toHom) ↔
    (∃ q : c.TheorySquare A.of.hom.val B.of.hom.val,
      c.StateSquare A.of.hom.val B.of.hom.val q) ∧
    Fixes p A.of.left B.of.left c.source.toHom ∧
    Fixes p A.of.right B.of.right c.target.toHom := by
  constructor
  · rintro ⟨e, ⟨hl, hr⟩, _⟩
    refine ⟨(c.square_iff _ _).2 ?_, ?_, ?_⟩
    · rw [← hl, ← hr]
      exact congrArg Subtype.val e.iso.hom.w
    · rw [← hl]
      exact (fixes_iff p _ _ _).2 e.iso.hom.left.property
    · rw [← hr]
      exact (fixes_iff p _ _ _).2 e.iso.hom.right.property
  · rintro ⟨square, hl, hr⟩
    let a : FixedTotalComparison p d A.of B.of := ⟨⟨c, square⟩, hl, hr⟩
    refine ⟨fixedChangeHomEquiv p d A B a, ⟨rfl, rfl⟩, ?_⟩
    rintro e ⟨h₁, h₂⟩
    apply Core.hom_ext
    apply Arrow.hom_ext
    · exact Subtype.ext h₁
    · exact Subtype.ext h₂

end SHIGURE.PolynomialRealizations.FixedShared
