import Formal.SHIGURE.Part5.Spectral.InvariantSection
import Formal.SHIGURE.Part5.Spectral.SpectrumScalar

/-!
# 定理D.8・16.32　不変スカラーによる支持多項式

## Implementation notes

構成16.8 の読み出しの各値をそれぞれ降下させてから、階数 1 の行列の特性多項式を
支持に沿って掛ける。二つの値が一致しても Source の添字を保ち、面への制限に必要な整除を得る。
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry
open CartesianMonoidalCategory
open scoped MonoidalCategory
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

variable {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S} (a : RightSchemeAction G X)
  {L R : Type u} [Finite R] (b : L → R → Γ(X.left, ⊤))
  (hb : ∀ l s, a.action.left.appTop.hom (b l s) = (fst X G.X).left.appTop.hom (b l s))

/-- 定理D.8 の試験スキームごとに得られるスカラーの値。 -/
abbrev readings (Y : All a) (l : L) (s : R) := scalar a (b l s) (hb l s) Y

/-- 定理D.8 のスカラーの場合の階数 1 の特性多項式の積。 -/
abbrev scalarProduct (Y : All a) := RootFamily.product (Spectral.scalarFactor (readings a b hb Y))

/-- 定理D.8 の任意の試験射に沿う不変スカラーの支持多項式の自然性。 -/
theorem scalarProduct_map {Y Y' : All a} (f : Y ⟶ Y') (l : L) (V : Set R) :
    (scalarProduct a b hb Y' l V).map f.base.appTop.hom = scalarProduct a b hb Y l V := by
  rw [scalarProduct, Spectral.scalar_product_map]
  have e : (fun i s => f.base.appTop.hom (readings a b hb Y' i s)) = readings a b hb Y :=
    funext fun i => funext fun s => scalar_map a _ (hb i s) f
  rw [e]

/-- 定理D.8 のスカラーの支持多項式はモニックで、空の支持も許す。 -/
theorem scalarProduct_monic (Y : All a) (l : L) (V : Set R) :
    (scalarProduct a b hb Y l V).Monic := by
  rw [scalarProduct, Spectral.scalarFactor_eq_linear]
  exact RootFamily.product_monic (RootFamily.linear_monic _) _ _

/-- 定理D.8 のスカラーの支持多項式は面に沿って整除関係にある。 -/
theorem scalarProduct_dvd (Y : All a) (l : L) {V W : Set R} (e : V ⊆ W) :
    scalarProduct a b hb Y l V ∣ scalarProduct a b hb Y l W :=
  RootFamily.product_dvd _ _ e

end SHIGURE.Diagnostic.Tests
