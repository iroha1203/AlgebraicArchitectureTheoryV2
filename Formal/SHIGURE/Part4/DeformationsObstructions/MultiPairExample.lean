import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPairPoint

/-! # A pair that cannot be lifted in Theorem 12.16 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
namespace Test.PairPoint
open MvPolynomial Algebra
variable (k : Type) [CommRing k]

/-- The quotient retaining both directions but no products. -/
abbrev First := (pairTop k).Lower

/-- Use the actual augmentation as scalar point. -/
scoped instance pointAlgebra : Algebra (First k) k := (pairTop k).base.toAlgebra

/-- The augmentation preserves the structural map. -/
scoped instance tower : IsScalarTower k (First k) k :=
  IsScalarTower.of_algebraMap_eq' (pairTop k).base.comp_algebraMap.symm

/-- Present the quotient by the two original variables. -/
def present : MvPolynomial (Fin 2) k →ₐ[k] First k :=
  (pairTop k).project.comp
    ((pairIso k).toAlgHom.comp (Ideal.Quotient.mkₐ k (powers k 2)))

/-- No extra generators are needed. -/
theorem onto : Function.Surjective (present k) :=
  (pairTop k).onto.comp ((pairIso k).surjective.comp Ideal.Quotient.mk_surjective)

/-- This presentation keeps both first-order coordinates. -/
def coords : Generators k (First k) (Fin 2) := Generators.ofAlgHom (present k) (onto k)

/-- The variables have their defining images. -/
theorem coord (i : Fin 2) : (coords k).val i = (pairTop k).project (two k i) :=
  congrArg (pairTop k).project (pairIso_apply k i)

/-- Their constant terms vanish. -/
theorem at_origin : center (coords k) = 0 := by
  funext i
  change (pairTop k).base ((coords k).val i) = 0
  rw [coord,TopLine.base_project]
  revert i
  exact Fin.forall_fin_two.mpr ⟨rfl,rfl⟩

end Test.PairPoint

end SHIGURE.Mixed
