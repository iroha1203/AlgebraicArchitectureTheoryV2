import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalTrivial
import Mathlib.Data.ZMod.Basic
import Mathlib.CategoryTheory.Discrete.Basic

/-! # A nonzero residual whose square ideal sheaf vanishes -/

noncomputable section
namespace SHIGURE.Conormal
open CategoryTheory CategoryTheory.Limits
universe u v w t


namespace Test
open Opposite

/-- One domain with coefficients modulo four. -/
abbrev ring : (Discrete Unit)ᵒᵖ ⥤ CommRingCat :=
  (Functor.const _).obj (CommRingCat.of (ZMod 4))

/-- The same infinitesimal law on each restriction. -/
def two : Residuals ring where
  values _ := ({2} : Set (ZMod 4))
  stable _ := fun h => h

/-- Choose the unique domain. -/
abbrev point := op (Discrete.mk ())

/-- In Section 12.7 the chosen residual is nonzero and belongs to the generated ideal. -/
theorem detected :
    (2 : ZMod 4) ∈ (two.generated ⊥).atObj point ∧ (2 : ZMod 4) ≠ 0 :=
  ⟨two.contains ⊥ (X := point) rfl,by decide⟩

/-- The square is zero although the generated ideal is nonzero. -/
theorem killed : ((two.generated ⊥).square ⊥).atObj point = ⊥ := by
  rw [Ideals.square,Ideals.close_bot]
  change (two.generated ⊥).atObj point * (two.generated ⊥).atObj point = ⊥
  rw [Residuals.generated,Ideals.close_bot]
  change Ideal.span ({2} : Set (ZMod 4)) * Ideal.span ({2} : Set (ZMod 4)) = ⊥
  rw [Ideal.span_singleton_mul_span_singleton,show (2 : ZMod 4) * 2 = 0 by decide,
    Ideal.span_singleton_eq_bot.mpr rfl]

/-- For the trivial topology in this test of Section 12.7, locality
holds for the ordinary span by the presence of the identity. -/
theorem local_span : two.span.Local ⊥ := by
  intro X x h
  rw [← two.span.close_bot X]
  exact (two.span.close_iff ⊥ x).mpr h

/-- Locality of a presheaf of ideals is a condition even before
imposing the ambient sheaf hypothesis. In the maximal topology the
empty sieve covers, yet one is not in the ordinary span of two. -/
theorem not_local_span : ¬ two.span.Local ⊤ := by
  intro h
  have hm := h (X := point) (1 : ZMod 4) (by trivial)
  change (1 : ZMod 4) ∈ Ideal.span ({2} : Set (ZMod 4)) at hm
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp hm
  exact (by decide : ∀ x : ZMod 4, x * 2 ≠ 1) a ha

end Test

end SHIGURE.Conormal
