import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceGlue

/-! # Strict matching for the actual integral protocol in Example 12.8 -/

noncomputable section
namespace SHIGURE.Alternating


open Cech

/-- Entrywise descent produces a sequence whose two restrictions agree with the input. -/
theorem recover_integral (p : lifts.Choices) (hp : lifts.Matches p) :
    ∃ x : ℕ → ℤ, ∀ s, castAt s x = (p s).val := by
  choose x hx using fun n => glue_entry p hp n
  refine ⟨x,fun s => ?_⟩
  funext n
  apply Subtype.ext
  exact (map_intCast (away (code (overlap U s))).val.toRingHom (x n)).trans (hx n s)

/-- Strict matching is proved by gluing the entries, independently of the obstruction. -/
theorem strict : Function.Bijective (lifts.matching globalCut global_nat) := by
  constructor
  · intro x y h
    apply Subtype.ext
    exact cast_injective (face edge 1) (congrArg Subtype.val
      (congrFun (congrArg Subtype.val h) (face edge 1)))
  · rintro ⟨p,hp⟩
    obtain ⟨x,hx⟩ := recover_integral p hp
    have e := reflect _ x p (hx (face edge 1))
    refine ⟨⟨x,(solution x).mpr e⟩,?_⟩
    apply Subtype.ext
    funext s
    exact Subtype.ext (hx s)

/-- Theorem 12.5 applies to the integer-valued solutions of the original protocol. -/
theorem global_iff : lifts.specified = 0 ↔ Nonempty (Lifts ℤ) :=
  lifts.specified_zero globalCut global_nat strict

end SHIGURE.Alternating
