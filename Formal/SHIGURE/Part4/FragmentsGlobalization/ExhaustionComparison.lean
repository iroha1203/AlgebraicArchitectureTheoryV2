import Formal.SHIGURE.Part4.HomologicalFoundations.TowerTotal

/-! # The canonical cone comparison of Construction 13.4

## Implementation notes

Use the kernel of the shift difference from Appendix C.4. A bare
degreewise bijection would forget the actual cochain maps to the
stages. The comparison below retains those maps as its coordinates.
-/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open CategoryTheory CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R] {C : CochainComplex (ModuleCat.{v} R) ℤ}
  {D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ} (r : ∀ n, D (n+1) ⟶ D n)
  (p : ∀ n, C ⟶ D n) (h : ∀ n, p (n+1) ≫ r n = p n)

/-- A coherent family of cochain maps takes values in the kernel of
the shift difference, regardless of any surjectivity hypothesis. -/
def collect (b : ℤ) : C.X b →ₗ[R] (degreeTower D r b).L :=
  (LinearMap.pi (fun n => ((p n).f b).hom)).codRestrict _
    (fun x => (mem_limit_iff (M := fun n => (degreeTower D r b).obj n)
      (degreeTower D r b).step _).mpr fun n =>
        ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (h n).symm b) x)

/-- The canonical comparison of the global complex with the shift kernel. -/
def comparison : C ⟶ limitComplex D r where
  f b := ModuleCat.ofHom (collect r p h b)
  comm' := by
    intro i j e
    change i + 1 = j at e
    subst j
    rw [limitComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext n
    exact ConcreteCategory.congr_hom ((p n).comm i (i+1)) x

/-- The comparison has the prescribed coordinates. -/
theorem comparison_apply (b : ℤ) (x : C.X b) (n : ℕ) :
    (((comparison r p h).f b) x).val n = (p n).f b x := rfl

end SHIGURE.Exhaustion
