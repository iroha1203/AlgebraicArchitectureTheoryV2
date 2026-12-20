import Formal.SHIGURE.Part5.Spectral.SpectrumProduct
import Formal.SHIGURE.Part5.Spectral.FramePoint
import Formal.SHIGURE.Part5.Spectral.UnaryTest

/-!
# 構成D.7・16.31　双対数上の階数一と空支持

## Implementation notes

例6.8 の加群層と原始記号を固定し、唯一の Source を支持に入れた場合と
入れない場合を比較する。階数一の特性多項式の次数を幾何点上で測るため、
双対数上であらかじめ固有値を選ぶ必要はない。
-/

open CategoryTheory AlgebraicGeometry Opposite SHIGURE.RealizationFamilies
open SHIGURE.RealizationFamilies.Quotient
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Spectral

open SHIGURE.FiniteRoot

open SHIGURE.RealizationFamilies.Quotient.Examples

variable (k : Type u) [CommRing k] (a : k)

/-- 構成D.7 の単一の原始式から生成する例6.8 の支持多項式。 -/
abbrev dualProduct := polynomial (sig := squareZeroSignature.{u}) (L := PUnit) (S := PUnit)
  (r := fun _ _ => PUnit.unit) (fun _ _ => single k) (squareZeroDualRealization k a) PUnit.unit

/-- 構成D.7 の空支持と一元支持は同じ例6.8 の幾何点で異なる根集合を与える。 -/
theorem dual_values_test {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ Spec (.of (DualNumber k))) :
    (values (dualProduct k a Set.univ) (Scalar.toChartMap x)).Nonempty ∧
      ¬ (values (dualProduct k a ∅) (Scalar.toChartMap x)).Nonempty := by
  constructor
  · let E := squareZeroDualRealization k a
    let h := E.property.1 PUnit.unit
    have h1 (V : Set PUnit.{u+1}) (v : V) : dualProduct k a V = (single k).factor E := by
      rw [dualProduct, polynomial, RootFamily.product_eq]
      rw [Finset.prod_eq_single v]
      · intro j _ hj
        exact (hj (Subsingleton.elim _ _)).elim
      · simp
    rw [h1 Set.univ ⟨PUnit.unit, trivial⟩]
    let e := (exists_point_frame h x).some
    change (values (characteristic ((single k).sheafMap E) h) _).Nonempty
    have hd : ((characteristic ((single k).sheafMap E) h).map
        (Scalar.toChartMap x)).natDegree = 1 := by
      rw [characteristic_map_pointMatrixIn _ h x e, Matrix.charpoly_natDegree_eq_dim,
        Fintype.card_fin]
    exact IsAlgClosed.exists_root _ (fun he => one_ne_zero
      (hd.symm.trans (by rw [Polynomial.natDegree, he]; rfl)))
  · rw [dualProduct, polynomial_empty]
    rintro ⟨y, hy⟩
    apply one_ne_zero (α := Ω)
    simpa only [mem_values, Polynomial.map_one, Polynomial.eval_one] using hy

end SHIGURE.Diagnostic.Spectral
