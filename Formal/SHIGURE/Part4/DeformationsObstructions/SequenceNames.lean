import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceCode

/-! # Reading the three denominators on ordered simplices -/

noncomputable section
namespace SHIGURE.Alternating


open Cech

/-- The first vertex uses the localization away from two. -/
theorem code_first (s : Simplex (Fin 2) 0) (h : s 0 = 0) :
    code (overlap U s) = 2 := by
  rw [overlap_vertex,h,code,if_pos (show point 3 ∈ (piece U 0).val from at_three.1)]

/-- The second vertex uses the localization away from three. -/
theorem code_second (s : Simplex (Fin 2) 0) (h : s 0 ≠ 0) :
    code (overlap U s) = 3 := by
  have e : (piece U (s 0)).val = domain 3 := if_neg h
  rw [overlap_vertex,code,e,if_neg at_three.2,if_pos at_two.2]

/-- Both primes are excluded from the double overlap. -/
theorem code_edge : code (overlap U edge) = 6 := by
  rw [code,intersection,← meet,if_neg (fun h => at_three.2 h.2),
    if_neg (fun h => at_two.1 h.1)]

end SHIGURE.Alternating
