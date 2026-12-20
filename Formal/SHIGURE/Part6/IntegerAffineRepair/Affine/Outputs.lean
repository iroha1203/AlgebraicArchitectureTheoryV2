import Mathlib.LinearAlgebra.Pi

/-! # Scalar coordinates on the permitted integer translations

Setting 21.22 uses a concrete integer vector as a correction. For an
affine network its coordinates are indexed by a permitted edge and a
state coordinate.

## Implementation notes

A numbering of this finite set determines both directions of the
coordinate conversion. Off the permitted set the decoded translation
is zero. Each permitted coordinate can be recovered by evaluating the
translated operation at any state and subtracting its reference value.
The numbering need not follow the order of occurrences along paths.
-/

namespace SHIGURE.Correction.Integral

variable {I : Type*} {p d : ℕ}

/-- Read an integer-valued array in an arbitrary scalar order. The same
construction applies to face residuals and to permitted edge values. -/
def coordinates (r : Fin p ≃ I × Fin d) :
    (I → Fin d → ℤ) →ₗ[ℤ] (Fin p → ℤ) :=
  ((LinearEquiv.curry ℤ ℤ I (Fin d)).symm.trans (LinearEquiv.funCongrLeft ℤ ℤ r)).toLinearMap

/-- Projection in scalar coordinates returns the named entry. -/
theorem coordinates_apply (r : Fin p ≃ I × Fin d) (a : I → Fin d → ℤ) (j : Fin p) :
    coordinates r a j = a (r j).1 (r j).2 := rfl

/-- All original face equations are retained after reindexing. -/
theorem coordinates_injective (r : Fin p ≃ I × Fin d) : Function.Injective (coordinates r) :=
  ((LinearEquiv.curry ℤ ℤ I (Fin d)).symm.trans (LinearEquiv.funCongrLeft ℤ ℤ r)).injective

variable (S : Set I) [DecidablePred (· ∈ S)] (c : Fin p ≃ ↥S × Fin d)

/-- Place the concrete integer correction on its allowed support and
extend by zero on every other edge. -/
def decode : (Fin p → ℤ) →ₗ[ℤ] (I → Fin d → ℤ) :=
  LinearMap.pi fun e => if h : e ∈ S then
    LinearMap.pi fun i => LinearMap.proj (c.symm (⟨e, h⟩, i)) else 0

/-- Every selected component uses its ordinary integer coordinate. -/
theorem decode_mem (a : Fin p → ℤ) (e : I) (he : e ∈ S) (i : Fin d) :
    decode S c a e i = a (c.symm (⟨e, he⟩, i)) := by
  rw [decode, LinearMap.pi_apply, dif_pos he]
  rfl

/-- Unselected edges receive no correction, independently of the input. -/
theorem decode_of_notMem (a : Fin p → ℤ) (e : I) (he : e ∉ S) :
    decode S c a e = 0 := by
  rw [decode, LinearMap.pi_apply, dif_neg he]
  rfl

/-- Restriction of the decoded translation to its permitted coordinates
recovers the entire vector, including in dimension zero. -/
theorem coordinates_decode (a : Fin p → ℤ) :
    coordinates c (fun e => decode S c a e.val) = a := by
  funext j
  rw [coordinates_apply, decode_mem S c a _ (c j).1.property]
  change a (c.symm (c j)) = a j
  rw [c.symm_apply_apply]

/-- A translation can be recovered exactly from a unique integer vector
precisely when all frozen translations vanish. -/
theorem existsUnique_decode_iff (h : I → Fin d → ℤ) :
    (∃! a, decode S c a = h) ↔ ∀ e ∉ S, h e = 0 := by
  constructor
  · rintro ⟨a, rfl, _⟩ e he
    exact decode_of_notMem S c a e he
  · intro hz
    refine ⟨coordinates c (fun e => h e.val), ?_, ?_⟩
    · funext e
      by_cases he : e ∈ S
      · funext i
        rw [decode_mem S c _ e he, coordinates_apply, c.apply_symm_apply]
      · rw [decode_of_notMem S c _ e he, hz e he]
    · rintro a rfl
      exact (coordinates_decode S c a).symm

end SHIGURE.Correction.Integral
