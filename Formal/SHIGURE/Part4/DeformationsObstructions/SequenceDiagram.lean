import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceNames
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceOverlap
import Formal.SHIGURE.Part4.DeformationsObstructions.CechLiftData

/-! # The coefficient and solution presheaves of (13.5) -/

noncomputable section
namespace SHIGURE.Alternating


open Cech CategoryTheory Opposite

/-- The coordinate ring in the common fraction field. -/
abbrev Coord (A : Region U) := ↥(away (code A))

/-- The actual kernels, restricted one entry at a time. -/
def coeff : Coeff.{0,0,0} U where
  obj A := AddCommGrpCat.of (Group (Coord A.unop))
  map f := AddCommGrpCat.ofHom (linear (cut (code_dvd (leOfHom f.unop))))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The solutions of the full protocol, with the corresponding restrictions. -/
def solutions : (Region U)ᵒᵖ ⥤ Type where
  obj A := Lifts (Coord A.unop)
  map f := ↾(restrict (cut (code_dvd (leOfHom f.unop))))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Each region admits a protocol solution via one of the two local sections. -/
theorem local_exists (A : Region U) : Nonempty (Lifts (Coord A)) := by
  obtain ⟨s,h⟩ := exists_vertex U A
  have d := code_dvd h
  by_cases e : s 0 = 0
  · rw [code_first s e] at d
    exact ⟨restrict (cut d) first⟩
  · rw [code_second s e] at d
    exact ⟨restrict (cut d) second⟩

/-- The actual data needed to take the Čech class of Theorem 12.5. -/
def lifts : Cech.Lifts.{0,0,0,0} coeff where
  P := solutions
  torsor A := by
    letI := local_exists A
    exact torsor (Coord A)
  empty A h := ((Set.nonempty_iff_ne_empty.mp (inhabited A)) h).elim
  compatible := by
    intro A B h g x
    apply Subtype.ext
    funext n
    exact map_add (cut (code_dvd h)) (g.val n) (x.val n)

end SHIGURE.Alternating
