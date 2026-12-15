import Formal.SHIGURE.Part4.DeformationsObstructions.JointPoints
import Formal.SHIGURE.Part4.DeformationsObstructions.QuotTorModel

/-!
# Changing residual generators in the same ambient algebra (Theorem 12.9)

The two membership tests express generation in both directions. They allow
redundant equations and arbitrary index sets. Equality in the arrow category
compares the resolved tensor, the classical target and the augmentation together.
-/

namespace SHIGURE.LawIntersection.Family
open CategoryTheory
universe u
variable {k B : Type u} [CommRing k] [CommRing B] [Algebra k B] (F G : Family k B)
  {s t : Set B} {R : Type u} [CommRing R] [Algebra k R]

/-- Criterion for a change of generators in Theorem 12.9, tested on the
evaluated Chapter 5 residuals and on the proposed generators. -/
theorem ideal_eq_span_iff :
    F.ideal = Ideal.span s ↔
      (∀ l e, F.laws.evaluate F.data (F.laws.residual l e) ∈ Ideal.span s) ∧
      s ⊆ F.ideal := by
  rw [le_antisymm_iff, F.ideal_le, Ideal.span_le]

/-- At every ambient point the new generators test the original primitive
equalities of Theorem 12.9, with the original assignment of quantities. -/
theorem holds_iff_generators
    (hF : ∀ l e, F.laws.evaluate F.data (F.laws.residual l e) ∈ Ideal.span s)
    (hs : s ⊆ F.ideal) (p : B →ₐ[k] R) :
    F.laws.Holds (fun j x => p (F.data j x)) ↔ ∀ b ∈ s, p b = 0 := by
  rw [F.holds_iff, F.ideal_eq_span_iff.mpr ⟨hF, hs⟩, Ideal.span_le]
  exact ⟨fun h _ hb => h hb, fun h b hb => h b hb⟩

/-- The common solution test of Theorem 12.9 uses the same point for both
families after independent changes of generators. -/
theorem test_generators
    (hF : ∀ l e, F.laws.evaluate F.data (F.laws.residual l e) ∈ Ideal.span s)
    (hs : s ⊆ F.ideal)
    (hG : ∀ l e, G.laws.evaluate G.data (G.laws.residual l e) ∈ Ideal.span t)
    (ht : t ⊆ G.ideal) (p : B →ₐ[k] R) :
    F.laws.Holds (fun j x => p (F.data j x)) ∧ G.laws.Holds (fun j x => p (G.data j x)) ↔
      (∀ b ∈ s, p b = 0) ∧ (∀ b ∈ t, p b = 0) :=
  and_congr (F.holds_iff_generators hF hs p) (G.holds_iff_generators hG ht p)

/-- Theorem 12.9. Changing both generating sets preserves the derived
intersection and its comparison with the classical intersection. -/
theorem comparison_eq_of_generators
    (hF : ∀ l e, F.laws.evaluate F.data (F.laws.residual l e) ∈ Ideal.span s)
    (hs : s ⊆ F.ideal)
    (hG : ∀ l e, G.laws.evaluate G.data (G.laws.residual l e) ∈ Ideal.span t)
    (ht : t ⊆ G.ideal) :
    Arrow.mk (comparison F.ideal G.ideal) =
      Arrow.mk (comparison (Ideal.span s) (Ideal.span t)) := by
  rw [F.ideal_eq_span_iff.mpr ⟨hF, hs⟩, G.ideal_eq_span_iff.mpr ⟨hG, ht⟩]

end SHIGURE.LawIntersection.Family
