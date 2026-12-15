import Formal.SHIGURE.Part4.DeformationsObstructions.DeltaFlatCycle

/-!
# Extension of cycle representatives in chain complexes (Theorem 12.9)

The cycle comparison is independent of the choice of the next degree.
It applies at zero as well, where the outgoing differential vanishes.
-/

noncomputable section
namespace SHIGURE.DerivedTensor.FlatChange
open CategoryTheory Limits HomologicalComplex

universe u v
variable {C : Type u} {D : Type v} [Category C] [Category D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Lift the compatibility of represented classes to arbitrary homological degrees. -/
theorem extend_class (K : ChainComplex C ℕ) {A : C} {i j : ℕ}
    (hj : (ComplexShape.down ℕ).next i = j)
    (x : A ⟶ K.X i) (hx : x ≫ K.d i j = 0)
    (hy : F.map x ≫ ((F.mapHomologicalComplex _).obj K).d i j = 0) :
    F.map (K.liftCycles x j hj hx ≫ K.homologyπ i) ≫ ((K.sc i).mapHomologyIso F).inv =
      ((F.mapHomologicalComplex _).obj K).liftCycles (F.map x) j hj hy ≫
        ((F.mapHomologicalComplex _).obj K).homologyπ i := by
  subst j
  rw [Iso.comp_inv_eq, Category.assoc]
  exact (map_class F (K.sc i) x hx hy).symm

end SHIGURE.DerivedTensor.FlatChange
