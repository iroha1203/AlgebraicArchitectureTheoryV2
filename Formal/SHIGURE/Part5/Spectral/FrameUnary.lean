import Formal.SHIGURE.Part5.Spectral.UnaryChange
import Formal.SHIGURE.Part5.Spectral.FrameGlobalChange

/-!
# 構成D.7・16.31　原始式の一因子

## Implementation notes

型の合う線形式の始域と終域を同じ sort に指定する。実現の担体ごとの
局所自由性を使い、同じ式の評価の自然性から特性多項式を比較する。
試験射の先で別の同型な実現を選んでも比較できるようにする。
-/

open CategoryTheory AlgebraicGeometry Opposite SHIGURE.RealizationFamilies
open SHIGURE.RealizationFamilies.Quotient
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Spectral

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
    {P : AffineLawPresentation k sig} {rank : sig.SortType → ℕ} {B T : Scheme.{u}}
    {b : B ⟶ Spec (CommRingCat.of k)} {s : sig.SortType} (t : Unary k sig s s)

/-- 構成D.7 の積の一因子。第6章の実現の指定階数を使う。 -/
def Unary.factor (E : SchemeRealization P rank b) : Polynomial Γ(B, ⊤) :=
  characteristic (t.sheafMap E) (E.property.1 s)

/-- 構成D.7 の一因子のモニック性。 -/
theorem Unary.factor_monic (E : SchemeRealization P rank b) : (t.factor E).Monic :=
  characteristic_monic (E.property.1 s) _

/-- 構成D.7 の指定階数が零の sort の読み出しは空積。 -/
theorem Unary.factor_zero_rank (E : SchemeRealization P rank b) (h : rank s = 0) :
    t.factor E = 1 := by
  have aux (n : ℕ) (hn : SchemeDescent.IsFiniteLocallyFreeOfRank (E.obj.carrier s) n)
      (en : n = 0) : characteristic (t.sheafMap E) hn = 1 := by
    subst n
    exact characteristic_empty _ _
  exact aux _ (E.property.1 s) h

/-- 定理D.8 の実現の同型に対する原始式の一因子の不変性。 -/
theorem Unary.factor_iso {E F : SchemeRealization P rank b} (i : E ≅ F) :
    t.factor E = t.factor F := by
  let j : E.obj.carrier s ≅ F.obj.carrier s :=
    { hom := i.hom.hom.onSort s
      inv := i.inv.hom.onSort s
      hom_inv_id := congrArg (fun m : E ⟶ E => m.hom.onSort s) i.hom_inv_id
      inv_hom_id := congrArg (fun m : F ⟶ F => m.hom.onSort s) i.inv_hom_id }
  exact characteristic_eq_of_iso (t.sheafMap E) (E.property.1 s)
    (t.sheafMap F) j (t.sheafMap_naturality i.hom)

/-- 定理D.8 の任意の試験射とその先での実現の同型に沿う特性多項式の比較。 -/
theorem Unary.factor_map (E : SchemeRealization P rank b) (f : T ⟶ B)
    {F : SchemeRealization P rank (f ≫ b)}
    (i : (schemeRealizationPullback P rank b f).obj E ≅ F) :
    (t.factor E).map f.appTop.hom = t.factor F := by
  refine Eq.trans ?_ (t.factor_iso i)
  exact (characteristic_map (t.sheafMap E) (E.property.1 s) f).trans
    (congrArg (fun A => characteristic A ((E.property.1 s).pullback (f := f)))
      (t.pullback_sheafMap E f))

end SHIGURE.Diagnostic.Spectral
