import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Readings

/-! # Extracting selected shared observations at both endpoints

Setting 20.24, preservation of the public compatibility equations.

## Implementation notes

The shared part of each added local block is read by projection. The
initial extraction maps are then combined with these row projections.
This gives decoders on the full public codomain without extending any
factor defined only on an image. An empty selection uses the same maps.
-/

namespace SHIGURE.LocalVisibility.Affine.Menu

open Matrix Smith
universe r i d j
variable {R : Type r} [CommRing R] {I : Type i} [DecidableEq I]
variable {E : Type d} [Fintype E] [LinearOrder E] {J : Type j}
variable {D : Data R I E} (M : Menu D J)

/-- Read an additional shared block off its first endpoint. -/
def readFirst (j : J) (d : E) (y : Fin (M.addDim j (D.left d)) → R) : Fin (M.q j d) → R :=
  unpack (M.q j) (headRows (tailRows (m := M.b j (D.left d)) y)) d

/-- Read an additional shared block off its second endpoint. -/
def readSecond (j : J) (d : E) (y : Fin (M.addDim j (D.right d)) → R) : Fin (M.q j d) → R :=
  unpack (M.q j) (tailRows (tailRows (m := M.b j (D.right d)) y)) d

/-- The copied rows on the first patch reproduce exactly the new shared value. -/
theorem readFirst_mulVec (j : J) (d : E) (x : Fin (D.n (D.left d)) → R) :
    M.readFirst j d (M.addLocal j (D.left d) *ᵥ x) =
      M.extraShared j d *ᵥ (D.first d *ᵥ x) := by
  unfold readFirst addLocal addDim
  rw [appendRows_mulVec, tailRows_append, appendRows_mulVec, headRows_append, stackRows_mulVec,
    unpack_pack, firstRows, place_self, Matrix.mulVec_mulVec]

/-- The copied rows on the second patch reproduce the same shared reading. -/
theorem readSecond_mulVec (j : J) (d : E) (x : Fin (D.n (D.right d)) → R) :
    M.readSecond j d (M.addLocal j (D.right d) *ᵥ x) =
      M.extraShared j d *ᵥ (D.second d *ᵥ x) := by
  unfold readSecond addLocal addDim
  rw [appendRows_mulVec, tailRows_append, appendRows_mulVec, tailRows_append, stackRows_mulVec,
    unpack_pack, secondRows, place_self, Matrix.mulVec_mulVec]

/-- Setting 20.24. Every additional shared reading is included in both
local publications, even before selecting a subset of the menu. -/
theorem available_add (j : J) :
    D.shared.Available (D.r (M.addLocal j)) (D.u (M.extraShared j)) :=
  fun d => ⟨M.readFirst j d, M.readSecond j d,
    funext fun x => (M.readFirst_mulVec j d x.val).symm,
    funext fun x => (M.readSecond_mulVec j d x.val).symm⟩

variable [Fintype J] [LinearOrder J] (s : Finset J)

/-- Combine the initial and additional extraction maps on the padded
public vectors. Unselected components are always zero. -/
def extract (i : I) (d : E) (f : (Fin (M.b₀ i) → R) → Fin (M.q₀ d) → R)
    (g : ∀ j, (Fin (M.addDim j i) → R) → Fin (M.q j d) → R)
    (y : Fin (M.b₀ i + size (fun j => M.addDim j i)) → R) :
    Fin (M.q₀ d + size (fun j => M.q j d)) → R :=
  Fin.append (f (headRows y)) (pack (fun j => M.q j d) fun j =>
    if j ∈ s then g j (unpack (fun j => M.addDim j i) (tailRows y) j) else 0)

/-- Decoding on a selected local reading gives the selected shared reading
when each selected block is decoded correctly. -/
theorem extract_mulVec (i : I) (d : E) (f : (Fin (M.b₀ i) → R) → Fin (M.q₀ d) → R)
    (g : ∀ j, (Fin (M.addDim j i) → R) → Fin (M.q j d) → R)
    (x : Fin (D.n i) → R) (z : Fin (D.w d) → R)
    (hf : f (M.initialLocal i *ᵥ x) = M.initialShared d *ᵥ z)
    (hg : ∀ j ∈ s, g j (M.addLocal j i *ᵥ x) = M.extraShared j d *ᵥ z) :
    M.extract s i d f g (M.localMatrix s i *ᵥ x) = M.sharedMatrix s d *ᵥ z := by
  rw [localMatrix, sharedMatrix, augment_mulVec, augment_mulVec, extract, headRows_append,
    tailRows_append, unpack_pack, hf, append_eq_iff, pack_eq_iff]
  refine ⟨rfl, fun j => ?_⟩
  by_cases hj : j ∈ s
  · simpa only [if_pos hj] using hg j hj
  · simp only [if_neg hj]

/-- The public compatibility equations of (20.7) hold after every
selection, using the supplied initial extraction maps on the first block. -/
theorem available (h : D.shared.Available (D.r M.initialLocal) (D.u M.initialShared)) :
    D.shared.Available (D.r (M.localMatrix s)) (D.u (M.sharedMatrix s)) := by
  intro d
  obtain ⟨f, g, hf, hg⟩ := h d
  refine ⟨M.extract s (D.left d) d f (fun j => M.readFirst j d),
    M.extract s (D.right d) d g (fun j => M.readSecond j d), ?_, ?_⟩
  · funext x
    exact (M.extract_mulVec s _ d f (fun j => M.readFirst j d) x.val
      (D.first d *ᵥ x.val) (congrFun hf x).symm
      (fun j _ => M.readFirst_mulVec j d x.val)).symm
  · funext x
    exact (M.extract_mulVec s _ d g (fun j => M.readSecond j d) x.val
      (D.second d *ᵥ x.val) (congrFun hg x).symm
      (fun j _ => M.readSecond_mulVec j d x.val)).symm

end SHIGURE.LocalVisibility.Affine.Menu
