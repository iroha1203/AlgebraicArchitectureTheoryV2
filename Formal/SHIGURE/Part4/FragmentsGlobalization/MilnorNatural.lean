import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorOriginal

/-! # Naturality in maps of primitive problems for Theorem 13.5 -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)
variable {C : CochainComplex (ModuleCat.{v} R) ℤ} (p : ∀ n, C ⟶ D n)
  (hp : ∀ n, p (n+1) ≫ r n = p n)

/-- Morphisms respecting all stage projections commute with the canonical
comparison, even when neither comparison is a quasi-isomorphism. -/
theorem natural (E : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (s : ∀ n, E (n+1) ⟶ E n)
    {B : CochainComplex (ModuleCat.{v} R) ℤ} (q : ∀ n, B ⟶ E n)
    (hq : ∀ n, q (n+1) ≫ s n = q n)
    (f : ∀ n, D n ⟶ E n) (hf : ∀ n, r n ≫ f n = f (n+1) ≫ s n)
    (g : C ⟶ B) (hg : ∀ n, p n ≫ f n = g ≫ q n) :
    toTotal D r p hp ≫ totalComplexMap D r E s f hf = g ≫ toTotal E s q hq := by
  have eq : Exhaustion.comparison r p hp ≫ limitComplexMap D r E s f hf =
      g ≫ Exhaustion.comparison s q hq := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext n
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (hg n) i) x
  rw [toTotal,Category.assoc,limitToTotal_natural,← Category.assoc,eq,
    Category.assoc,toTotal]

end SHIGURE.Milnor
