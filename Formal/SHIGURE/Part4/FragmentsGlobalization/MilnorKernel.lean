import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorDifference

/-! # The compatible-family complex in (13.3) -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)

/-- A compatible family is closed exactly when closed coordinatewise. -/
theorem kernel_closed (i : ℤ) (x : (degreeTower D r i).L) :
    x ∈ Closed (limitComplex D r) i ↔ productD D r i (i+1) x.val = 0 := by
  change (limitComplex D r).d i (i+1) x = 0 ↔ _
  rw [limitComplex_d]
  exact Subtype.ext_iff

/-- Read the differential on a compatible family, without reindexing the
primitive after fixing the predecessor. -/
theorem kernel_d (i : ℤ) (x : (degreeTower D r (i-1)).L)
    (z : (degreeTower D r i).L) :
    (limitComplex D r).d (i-1) i x = z ↔ productD D r (i-1) i x.val = z.val := by
  suffices ∀ a b : ℤ, a+1 = b → ∀ y : (degreeTower D r a).L, ∀ w : (degreeTower D r b).L,
      (limitComplex D r).d a b y = w ↔ productD D r a b y.val = w.val from
    this _ _ (sub_add_cancel i 1) x z
  rintro a _ rfl y w
  rw [limitComplex_d]
  exact Subtype.ext_iff

/-- The surjectivity needed to normalize representatives follows from
the recursive lifting of Appendix C.4 in that same degree. -/
theorem phi_onto (h : ∀ n q, Function.Surjective ((r n).f q)) (i : ℤ) :
    Function.Surjective (degreeTower D r i).phi :=
  shift_surjective (M := fun n => (degreeTower D r i).obj n)
    (degreeTower D r i).step (fun n => h n i)

end SHIGURE.Milnor
