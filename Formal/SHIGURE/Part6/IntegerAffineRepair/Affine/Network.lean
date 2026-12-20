import Formal.SHIGURE.Part6.IntegerAffineRepair.Affine.Data
import Formal.SHIGURE.Part6.IntegerAffineRepair.Affine.Outputs
import Formal.SHIGURE.Part6.RepairObservation.Network.Primitive

/-! # The integer matrix equation of an affine network

Construction 21.1 and Setting 21.22. Use the translations, path
differentials and signed defect computed from the primitive operations
over the integers to construct both matrices and the constant term.

## Implementation notes

An order of the allowed edge coordinates and an order of all face
coordinates suffice. Taking the matrix of each computed linear map
uses the original integer coordinates. Including fixed faces as rows
keeps the equality on every named face, even before restricting the
inputs by the known information. A solution decodes to a translation
of the original operations and can be recovered from their values.
-/

namespace SHIGURE.Correction.Integral

open Ariadne Ariadne.Network Matrix
universe w t u l
variable {V : Type w} [Quiver.{t} V] {K : Cells.{w,t,u,l} V} {n p q d : ℕ}
  (D : Primitives ℤ (Fin n → ℤ) (Fin d → ℤ) K)
  (S : Set (Edge V)) [DecidablePred (· ∈ S)]
  (c : Fin p ≃ ↥S × Fin d) (r : Fin q ≃ K.F × Fin d)
  (v₀ : Fin n → ℤ) (N : AddSubgroup (Fin n → ℤ))

/-- Setting 21.22. Extract (21.14) by taking the integer columns of
the restricted differential and of the negative input coefficient. -/
def system : Data n p q where
  D := LinearMap.toMatrix' ((coordinates r).comp ((faceMap D.M K).comp (decode S c)))
  B := LinearMap.toMatrix' ((coordinates r).comp (-D.defectMap))
  b := coordinates r (-D.delta 0)
  v₀ := v₀
  N := N

local notation "P" => system D S c r v₀ N

/-- The input of the computed system retains the entire specified coset. -/
theorem mem_system (v : Fin n → ℤ) : v ∈ (P).F ↔ v - v₀ ∈ N := Iff.rfl

/-- Every correction column is calculated by the path differential
of Construction 21.1, with zero shifts on the frozen edges. -/
theorem system_D (a : Fin p → ℤ) :
    (P).D *ᵥ a = coordinates r (faceMap D.M K (decode S c a)) :=
  LinearMap.toMatrix'_mulVec _ _

/-- The input operator comes from the translations and comparisons
along the two sides of each face. -/
theorem system_B (v : Fin n → ℤ) :
    (P).B *ᵥ v = coordinates r ((-D.defectMap) v) :=
  LinearMap.toMatrix'_mulVec _ _

/-- The whole affine right hand side recovers the negative defect of
the primitive operations evaluated at this input. -/
theorem system_rhs (v : Fin n → ℤ) :
    (P).E.rhs v = coordinates r (-D.delta v) := by
  rw [Data.rhs_eq, system_B]
  change coordinates r (-D.delta 0) + _ = _
  rw [← map_add, D.delta_zero, D.delta_affine v, neg_add, LinearMap.neg_apply]

/-- The decoded integer value is a postcomposition by a translation of
the original named edge. Every edge outside the chosen set stays fixed. -/
theorem restore_edge (v : Fin n → ℤ) (a : Fin p → ℤ) (e : Edge V) (z : Fin d → ℤ) :
    D.M e z + (D.translations v + decode S c a) e =
      decode S c a e + D.edge v e z ∧
    (e ∉ S → D.M e z + (D.translations v + decode S c a) e = D.edge v e z) := by
  refine ⟨D.corrected_edge _ _ _ _, fun he => ?_⟩
  rw [D.corrected_edge, decode_of_notMem S c a e he, zero_add]

/-- The restored operations determine the entire answer vector. For
each permitted edge it is enough to compare values at one state. -/
theorem recover_values (v : Fin n → ℤ) (a : Fin p → ℤ) (z : ↥S → Fin d → ℤ) :
    coordinates c (fun e => D.M e.val (z e) + (D.translations v + decode S c a) e.val -
      D.edge v e.val (z e)) = a := by
  simp only [D.corrected_edge, add_sub_cancel_right]
  exact coordinates_decode S c a

variable (align : ∀ f, linearPart D.M (K.left f) = linearPart D.M (K.right f))

include align in
/-- Construction 21.1 over the integers. Concrete output validity is
equivalent to all the physical face equalities on all integer states. -/
theorem valid_iff_laws (v : Fin n → ℤ) (a : Fin p → ℤ) :
    (P).E.Valid v (some a) ↔
      ∀ f z, D.compare v f (evaluate D.M (D.translations v + decode S c a) (K.left f) z) =
        evaluate D.M (D.translations v + decode S c a) (K.right f) z := by
  rw [Data.valid_some_iff, system_D, system_B, D.corrected_iff align]
  change coordinates r _ = coordinates r (-D.delta 0) + _ ↔ _
  rw [← map_add, (coordinates_injective r).eq_iff]

include align in
/-- The failure symbol in (21.14) excludes exactly the supported
integer translations satisfying every physical face. -/
theorem failure_iff_no_repair (v : Fin n → ℤ) :
    (P).E.Valid v none ↔ ¬ ∃ h : Edge V → Fin d → ℤ,
      (∀ e ∉ S, h e = 0) ∧
      ∀ f z, D.compare v f (evaluate D.M (D.translations v + h) (K.left f) z) =
        evaluate D.M (D.translations v + h) (K.right f) z := by
  rw [Correction.valid_none]
  apply not_congr
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨decode S c a, decode_of_notMem S c a, (valid_iff_laws D S c r v₀ N align v a).mp ha⟩
  · rintro ⟨h, support, laws⟩
    obtain ⟨a, rfl, _⟩ := (existsUnique_decode_iff S c h).mpr support
    exact ⟨a, (valid_iff_laws D S c r v₀ N align v a).mpr laws⟩

end SHIGURE.Correction.Integral
