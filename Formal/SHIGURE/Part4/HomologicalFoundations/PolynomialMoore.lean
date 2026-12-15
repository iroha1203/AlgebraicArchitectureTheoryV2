import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.AlgebraicTopology.MooreComplex

/-!
# Elements of the normalized Moore complex (Appendices C.1 and C.3)

Implementation notes. Work directly with the subobjects in Mathlib's
`normalizedMooreComplex` so that exactness applies to its differentials.
Mapping the free module on one generator into a simplicial module recovers
the elementwise criterion without constructing a second complex.
-/

noncomputable section
namespace SHIGURE.PolynomialResolution
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial
universe u

attribute [local instance] Abelian.hasPullbacks

/-- The universal property of the intersection of face kernels used by
`incl_range`. It holds in any abelian category. -/
private theorem factors_iff_faces {C : Type*} [Category* C] [Abelian C]
    (Y : SimplicialObject C) (n : ℕ) {T : C} (f : T ⟶ Y _⦋n+1⦌) :
    (NormalizedMooreComplex.objX Y (n+1)).Factors f ↔
      ∀ i : Fin (n+1), f ≫ Y.δ i.succ = 0 := by
  rw [NormalizedMooreComplex.objX_add_one, Subobject.finset_inf_factors]
  exact ⟨fun h i => (kernelSubobject_factors_iff _ _).mp (h i (Finset.mem_univ i)),
    fun h i _ => kernelSubobject_factors _ _ (h i)⟩

variable {k : Type u} [CommRing k] (X : SimplicialObject (ModuleCat.{u} k))

/-- Inclusion of the normalized chains of Appendix C.3 into the simplicial
module in each degree, using the representative chosen by Mathlib. -/
abbrev incl (n : ℕ) :
    ((normalizedMooreComplex (ModuleCat.{u} k)).obj X).X n ⟶ X _⦋n⦌ :=
  (NormalizedMooreComplex.objX X n).arrow

/-- Equality of normalized chains can be checked after applying `incl`. -/
theorem incl_injective (n : ℕ) : Function.Injective (incl X n).hom :=
  (ModuleCat.mono_iff_injective (NormalizedMooreComplex.objX X n).arrow).mp inferInstance

/-- Every degree-zero simplex is available for the augmentation via `incl`. -/
theorem incl_zero_surjective : Function.Surjective (incl X 0).hom :=
  (ModuleCat.epi_iff_surjective (⊤ : Subobject (X _⦋0⦌)).arrow).mp inferInstance

/-- The positive faces test membership in the image of `incl`. This lets
the contraction in Appendix C.3 lift a cycle to a normalized chain. -/
theorem incl_range (n : ℕ) (x : X _⦋n+1⦌) :
    (∃ y, incl X (n+1) y = x) ↔ ∀ i : Fin (n+1), X.δ i.succ x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ i
    have h := (factors_iff_faces X n _).mp
      (Subobject.factors_self (NormalizedMooreComplex.objX X (n+1))) i
    exact ConcreteCategory.congr_hom h y
  · intro hx
    let f : ModuleCat.of k k ⟶ X _⦋n+1⦌ :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton k _ x)
    have h : (NormalizedMooreComplex.objX X (n+1)).Factors f := by
      apply (factors_iff_faces X n f).mpr
      intro i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      change (X.δ i.succ).hom ((r : k) • x) = 0
      rw [map_smul, show (X.δ i.succ).hom x = 0 from hx i, smul_zero]
    refine ⟨(Subobject.factorThru _ f h) (1 : k), ?_⟩
    exact (ConcreteCategory.congr_hom (Subobject.factorThru_arrow _ f h) (1 : k)).trans
      (LinearMap.toSpanSingleton_apply_one k _ x)

/-- Under `incl` the differential in Appendix C.3 is the zeroth face. -/
theorem incl_d (n : ℕ) :
    ((normalizedMooreComplex (ModuleCat.{u} k)).obj X).d (n+1) n ≫ incl X n =
      incl X (n+1) ≫ X.δ (0 : Fin (n+2)) := by
  rw [normalizedMooreComplex_objD]
  cases n <;> simp [incl, NormalizedMooreComplex.objD]

end SHIGURE.PolynomialResolution
