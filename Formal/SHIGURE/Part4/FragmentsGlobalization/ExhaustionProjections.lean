import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionComparison

/-! # Universal properties of the shift kernel in Construction 13.4 -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open CategoryTheory CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R] {C : CochainComplex (ModuleCat.{v} R) ℤ}
  {D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ} (r : ∀ n, D (n+1) ⟶ D n)
  (p : ∀ n, C ⟶ D n) (h : ∀ n, p (n+1) ≫ r n = p n)

/-- The projection of the Appendix C.4 limit to a given stage. -/
def evaluate (n : ℕ) : limitComplex D r ⟶ D n where
  f b := ModuleCat.ofHom ((LinearMap.proj n).comp (degreeTower D r b).L.subtype)
  comm' := by
    intro i j e
    change i + 1 = j at e
    subst j
    rw [limitComplex_d]
    rfl

/-- The adjacent projection equation is the kernel condition. -/
theorem evaluate_step (n : ℕ) : evaluate r (n+1) ≫ r n = evaluate r n := by
  apply HomologicalComplex.Hom.ext
  funext b
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact ((mem_limit_iff (M := fun n => (degreeTower D r b).obj n)
    (degreeTower D r b).step _).mp x.property n).symm

/-- Factoring a compatible cone realizes each of its legs. -/
theorem comparison_evaluate (n : ℕ) :
    comparison r p h ≫ evaluate r n = p n := by
  apply HomologicalComplex.Hom.ext
  funext b
  exact ModuleCat.hom_ext (LinearMap.ext fun x => comparison_apply r p h b x n)

include h in
/-- There is exactly one factorization of any compatible family
of cochain maps through this complex. -/
theorem universal :
    ∃! f : C ⟶ limitComplex D r, ∀ n, f ≫ evaluate r n = p n := by
  refine ⟨comparison r p h,comparison_evaluate r p h,?_⟩
  intro f hf
  apply HomologicalComplex.Hom.ext
  funext b
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext n
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (hf n) b) x

end SHIGURE.Exhaustion
