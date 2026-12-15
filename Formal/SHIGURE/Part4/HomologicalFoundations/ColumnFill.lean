import Formal.SHIGURE.Part4.HomologicalFoundations.ColumnKernel
import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyAugment
import Formal.SHIGURE.Part4.HomologicalFoundations.GridExact

/-! # Assembling surjective column comparisons (C.1)

The uppermost possible horizontal index of a cycle gives a vertical cycle.
For a kernel cycle the primitive can be taken in the kernel of that column.
The signed correction then lowers the bound on the horizontal support.
-/

namespace SHIGURE.Transitivity.Grid
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
variable {R : Type u} [CommRing R] {K L : Grid R} (f : K ⟶ L)
  (hs : ∀ i j, Function.Surjective (component f i j)) (hq : ∀ i, QuasiIso (f.f i))

/-- If a vertical primitive belongs to the kernel, its signed correction
still belongs to the kernel of the total map. -/
theorem correction_kernel {n i j : ℕ} (e : i+j = n) (y : K.cell i (j+1))
    (hy : component f i (j+1) y = 0) :
    onDiagonal f (n+1) (correction e y) = 0 := by
  rw [correction, onDiagonal_single, map_smul, hy, smul_zero]
  apply Subtype.ext
  simp only [single, Pi.single_zero]
  rfl

include hs hq in
/-- A primitive in the kernel of the last possible nonzero column. -/
theorem column_primitive {i j n : ℕ} (x : K.diagonal n) (e : i+j = n)
    (hx : onDiagonal f n x = 0)
    (hc : ∀ m (h : n = m+1), K.differential m (h ▸ x) = 0)
    (hr : ∀ q, x.val (i+1) q = 0) :
    ∃ y, component f i (j+1) y = 0 ∧ K.v i j y = x.val i j := by
  have hz : component f i j (x.val i j) = 0 :=
    congrArg (fun z : L.diagonal n => z.val i j) hx
  refine lift_in_kernel (f.f i) (hs i) (hq i) j _ hz ?_
  rintro m rfl
  exact vertical_cycle x e hc hr

include hs hq in
/-- Fill kernel cycles in columns below b by induction on b. -/
theorem column_fill (n b : ℕ) (hb : b ≤ n+1) (x : K.diagonal n)
    (hx : onDiagonal f n x = 0)
    (hc : ∀ m (h : n = m+1), K.differential m (h ▸ x) = 0)
    (hr : ∀ p q, b ≤ p → x.val p q = 0) :
    ∃ y, onDiagonal f (n+1) y = 0 ∧ K.differential n y = x := by
  induction b generalizing x with
  | zero =>
    refine ⟨0, map_zero _, ?_⟩
    rw [map_zero]
    exact Subtype.ext (funext fun p => funext fun q => (hr p q (Nat.zero_le _)).symm)
  | succ i ih =>
    have e : i+(n-i) = n := by omega
    obtain ⟨y, hy, he⟩ := column_primitive f hs hq x e hx hc (fun q => hr _ q le_rfl)
    let t := correction e y
    have ht : onDiagonal f (n+1) t = 0 := correction_kernel f e y hy
    have hz : onDiagonal f n (x - K.differential n t) = 0 := by
      rw [map_sub, hx, ← onDiagonal_d, ht, map_zero, sub_self]
    have hz' : ∀ m (h : n = m+1), K.differential m (h ▸ (x - K.differential n t)) = 0 := by
      intro m h
      subst n
      rw [map_sub, hc m rfl, differential_sq, sub_self]
    obtain ⟨z, hzero, hd⟩ := ih (by omega) _ hz hz' (below_after_step x e hr y he)
    exact ⟨z+t, by rw [map_add, hzero, ht, add_zero], by rw [map_add, hd, sub_add_cancel]⟩

include hs hq in
/-- A degreewise surjective quasi-isomorphism in each column induces a
quasi-isomorphism of first-quadrant total complexes. -/
theorem totalMap_quasiIso : QuasiIso (totalMap f) := by
  apply quasiIso_of_kernel _ (onDiagonal_surjective f hs)
  intro n x hx hc
  have h : ∀ m (e : n = m+1), K.differential m (e ▸ (show K.diagonal n from x)) = 0 := by
    intro m e
    subst n
    have he := hc m rfl
    rw [total_d] at he
    exact he
  rw [total_d]
  exact column_fill f hs hq n (n+1) le_rfl x hx h
    (fun p q h => (show K.diagonal n from x).property p q (by omega))

end SHIGURE.Transitivity.Grid
