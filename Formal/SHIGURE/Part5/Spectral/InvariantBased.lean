import Formal.SHIGURE.Part5.Spectral.InvariantComplex
import Formal.SHIGURE.Part5.Spectral.TestAtlas
import Formal.SHIGURE.Part5.Spectral.TestAction

/-!
# 定理D.8・16.32　原始式の特性多項式の係数によるスカラー診断

## Implementation notes

構成D.7 の一元支持の多項式から次数を指定して構成16.8 のスカラーを得る。
固有値の選択では任意の基底変更に沿う大域切断が得られないため、
係数を直接取り出す。係数の不変性は第6章の作用図式上の多項式の一致から導き、
任意の基底付き実現での値をその基底の行列から計算する。
-/

open CategoryTheory AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

open SHIGURE.RealizationFamilies SHIGURE.RealizationFamilies.Quotient
open SHIGURE.SmallEtale
open scoped RootFamily
attribute [local instance] hasSheafifyModule

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
  (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ) [Finite sig.SortType]
  {L S : Type u} [Finite S] {r : L → S → sig.SortType}
  (t : ∀ l s, Spectral.Unary k sig (r l s) (r l s)) (n : ℕ)

/-- 定理D.8 の不変スカラーの例。構成D.7 の原始式と第6章の普遍実現から
各添字ごとに特性多項式の任意の次数の係数を読む。 -/
def basedCoefficient (l : L) (s : S) : Γ(basedScheme P rank, ⊤) :=
  (Spectral.polynomial t (basedUniversal P rank) l {s}).coeff n

/-- 定理D.8 の `basedCoefficient` の計算補題。第6章の任意の基底付き実現で
読み出すと、構成16.31 の原始式をその基底で表した行列の特性多項式の係数を得る。 -/
theorem basedCoefficient_basedPoint {B : Scheme.{u}} {b : B ⟶ Spec (CommRingCat.of k)}
    (E : Marked.SchemeBasedRealization P rank b) (l : L) (s : S) :
    (basedPoint P rank E).left.appTop.hom (basedCoefficient P rank t n l s) =
      ((t l s).basedMatrix E).charpoly.coeff n := by
  classical
  rw [basedCoefficient, ← Polynomial.coeff_map, polynomial_basedPoint_charpoly,
    RootFamily.product_eq, Finset.prod_eq_single (⟨s, rfl⟩ : ({s} : Set S))]
  · intro i _ hi
    exact (hi (Subsingleton.elim _ _)).elim
  · simp

/-- 定理D.8 の `basedCoefficient` の不変性。式 (6.4) の共役から得た
`polynomial_action` を使い、有限ソート・固定階数以外に群の仮定を加えない。 -/
theorem basedCoefficient_action (l : L) (s : S) :
    (basedAction P rank).action.left.appTop.hom (basedCoefficient P rank t n l s) =
      (fst (Over.mk (basedSchemeBase P rank))
        (frameGroup (k := k) (sig := sig) rank).X).left.appTop.hom
          (basedCoefficient P rank t n l s) := by
  have e := Polynomial.ext_iff.mp (polynomial_action P rank t l {s}) n
  rw [Polynomial.coeff_map, Polynomial.coeff_map] at e
  exact e

/-- 定理D.8・16.32 の第6章の商への適用。構成D.7 の係数を階数 1 の
自己準同型として降ろした層複体から標準アトラスで構成16.8 を復元する。
支持と診断係数環は構成16.8 に従い、群の滑らかさは `frameGroup_smooth` で得る。 -/
def basedCoefficientAtlasIso (Λ : Type u) [Ring Λ] [Finite L] {K : Cells.{u}}
    (U : Support K S) (h : U.FaceMono) :
    ((evaluation (smooth_restrict (basedAction P rank)) (atlas P rank) Λ).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (scalarDescent (basedAction P rank) (basedCoefficient P rank t n)
        (basedCoefficient_action P rank t n) Λ U h) ≅
    RootFamily.scalarComplex (basedScheme P rank).toSpecΓ (basedCoefficient P rank t n) Λ U h := by
  haveI := frameGroup_smooth (k := k) (sig := sig) rank
  exact scalarAtlasIso (basedAction P rank) (basedCoefficient P rank t n)
    (basedCoefficient_action P rank t n) Λ U h

end SHIGURE.Diagnostic.Tests
