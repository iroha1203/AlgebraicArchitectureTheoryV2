import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Extended
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Shared

/-! # Selected affine matrices as products of public readings

Setting 20.24 and Proposition 20.26.

## Implementation notes

Zero padding gives every matrix a fixed number of rows. The product
observation of Setting 20.24 instead retains just the selected factors.
We prove that equality of readings is identical, directly on the
original candidates and shared values. This identifies both visibility
and the public matching set without choosing any candidate representatives.
-/

namespace SHIGURE.LocalVisibility.Affine.Menu

open Matrix Smith
universe r i d j
variable {R : Type r} [CommRing R] {I : Type i} {E : Type d} {J : Type j}
variable {D : Data R I E} (M : Menu D J)
variable [DecidableEq I] [Fintype E] [LinearOrder E]

/-- Interpret the input matrices as the initial and additional readings of
Setting 20.24, including the two copies of each shared addition. -/
abbrev toMenu : Supplement.Menu D.shared J where
  initial :=
    { localValue := fun i => Fin (M.b₀ i) → R
      sharedValue := fun d => Fin (M.q₀ d) → R
      r := D.r M.initialLocal
      u := D.u M.initialShared }
  extra j :=
    { localValue := fun i => Fin (M.addDim j i) → R
      sharedValue := fun d => Fin (M.q j d) → R
      r := D.r (M.addLocal j)
      u := D.u (M.extraShared j) }

/-- The initial endpoint maps suffice for the full menu because the
generated additional matrices include the shared observations. -/
theorem toMenu_available (h : D.shared.Available (D.r M.initialLocal) (D.u M.initialShared)) :
    M.toMenu.Available := ⟨h, M.available_add⟩

variable [Fintype J] [LinearOrder J] (s : Finset J)

/-- Both the matrix and product versions of a selected publication
satisfy the original endpoint extraction equations. -/
theorem selected_available (h : D.shared.Available (D.r M.initialLocal) (D.u M.initialShared)) :
    D.shared.Available (D.r (M.localMatrix s)) (D.u (M.sharedMatrix s)) ∧
      D.shared.Available (M.toMenu.r s) (M.toMenu.u s) :=
  ⟨M.available s h, M.toMenu.available (M.toMenu_available h) s⟩

/-- Local equality with the selected matrix is equality of the product
of initial and selected observations. -/
theorem local_iff_product (i : I) (x y : D.X i) :
    D.r (M.localMatrix s) i x = D.r (M.localMatrix s) i y ↔
      M.toMenu.r s i x = M.toMenu.r s i y :=
  (M.local_eq_iff s i x y).trans (M.toMenu.r_eq_iff s i x y).symm

/-- Shared equality with the selected matrix is product equality at
that very overlap. -/
theorem shared_iff_product (d : E) (x y : Fin (D.w d) → R) :
    D.u (M.sharedMatrix s) d x = D.u (M.sharedMatrix s) d y ↔
      M.toMenu.u s d x = M.toMenu.u s d y :=
  (M.shared_eq_iff s d x y).trans (M.toMenu.u_eq_iff s d x y).symm

/-- The matrix visibility test coincides with factorization through
the selected product on the whole affine candidate set. -/
theorem visible_iff_product (i : I) :
    Visible (D.r (M.localMatrix s) i) (D.e i) ↔ Visible (M.toMenu.r s i) (D.e i) :=
  ⟨fun h => h.refine fun x y => (M.local_iff_product s i x y).mpr,
    fun h => h.refine fun x y => (M.local_iff_product s i x y).mp⟩

/-- The same original tuples pass the two public tests. -/
theorem published_eq_product :
    D.shared.published D.F (D.u (M.sharedMatrix s)) =
      D.shared.published D.F (M.toMenu.u s) := by
  apply Set.ext
  intro x
  exact forall_congr' fun d => M.shared_iff_product s d _ _

/-- The simultaneous test in the original affine matrix coordinates. -/
def Good : Prop :=
  (∀ i, Visible (D.r (M.localMatrix s) i) (D.e i)) ∧
    D.shared.Faithful D.F (D.u (M.sharedMatrix s))

/-- Proposition 20.26 decides exactly the sufficiency of Setting 20.24. -/
theorem good_iff_sufficient :
    M.Good s ↔ M.toMenu.Sufficient D.e (fun _ => {0}) s := by
  rw [Good, Shared.Faithful, published_eq_product]
  exact and_congr (forall_congr' (M.visible_iff_product s)) Iff.rfl

end SHIGURE.LocalVisibility.Affine.Menu
