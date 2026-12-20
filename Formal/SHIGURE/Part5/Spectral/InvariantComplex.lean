import Formal.SHIGURE.Part5.Spectral.InvariantProduct
import Formal.SHIGURE.Part5.Spectral.TestOrbit
import Formal.SHIGURE.Part5.Spectral.TestChain

/-!
# 定理D.8・16.32　構成16.8 の商スタックへの降下

## Implementation notes

構成16.8 のスカラーと階数 1 の特性多項式の積の一致を使い、降下した複体を
任意の滑らかな試験スキーム上で元のスカラー診断と比較する。
標準アトラスを試験対象に取るときだけ群の滑らかさを使う。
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
  (Λ : Type u) [Ring Λ] [Finite L] {K : Cells.{u}} (U : Support K R) (h : U.FaceMono)
open SHIGURE.SmallEtale
open scoped RootFamily
attribute [local instance] hasSheafifyModule

/-- 定理D.8 の不変スカラーの滑らかな試験圏上の支持多項式。 -/
abbrev scalarCoefficients (Y : Site a) := scalarProduct a b hb Y.obj

/-- 定理D.8 のスカラー読み出しから得た商スタック上の層複体。 -/
abbrev scalarDescent :
    CochainComplex (Sheaf (smoothTopology a) (ModuleCat.{u+1} Λ)) ℤ :=
  complex (scalarCoefficients a b hb) (fun f => scalarProduct_map a b hb f.hom)
    (fun Y => scalarProduct_dvd a b hb Y.obj) (smooth_restrict a) Λ U h

/-- 定理D.8 の階数 1 の特性多項式の複体への比較。 -/
def scalarDescentIso (Y : Site a) :
    ((evaluation (smooth_restrict a) Y Λ).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (scalarDescent a b hb Λ U h) ≅
    RootFamily.complex Y.obj.base.toSpecΓ (scalarProduct a b hb Y.obj)
      (scalarProduct_dvd a b hb Y.obj) Λ U h :=
  complexIso (scalarCoefficients a b hb) (fun f => scalarProduct_map a b hb f.hom)
    (fun Z => scalarProduct_dvd a b hb Z.obj) (smooth_restrict a) Λ Y U h

/-- 定理D.8 の任意の試験スキームでの構成16.8 の復元。 -/
def scalarIso (Y : Site a) :
    ((evaluation (smooth_restrict a) Y Λ).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (scalarDescent a b hb Λ U h) ≅
    RootFamily.scalarComplex Y.obj.base.toSpecΓ (readings a b hb Y.obj) Λ U h :=
  scalarDescentIso a b hb Λ U h Y ≪≫
    eqToIso (Spectral.complex_scalarFactor_eq_scalarComplex _ _ _ _ _)

/-- 定理D.8 のスカラーの降下の比較は切断の制限から得られる。 -/
theorem scalarDescentIso_compare {Y Y' : Site a} (f : Y ⟶ Y') :
    (NatTrans.mapHomologicalComplex (evaluationChange (smooth_restrict a) Λ f)
      (ComplexShape.up ℤ)).app (scalarDescent a b hb Λ U h) ≫ (scalarDescentIso a b hb Λ U h Y).hom =
    ((backward f.hom.base Λ).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (scalarDescentIso a b hb Λ U h Y').hom ≫
        (RootFamily.changeComplexIso (scalarProduct a b hb Y'.obj) (scalarProduct a b hb Y.obj)
          (scalarProduct_dvd a b hb Y'.obj) (scalarProduct_dvd a b hb Y.obj)
          f.hom.base.appTop.hom f.hom.base (Scheme.toSpecΓ_naturality f.hom.base).symm
          (scalarProduct_map a b hb f.hom) (scalarProduct_monic a b hb Y'.obj) Λ U h).hom :=
  complexIso_compare (scalarCoefficients a b hb) (fun g => scalarProduct_map a b hb g.hom)
    (fun Z => scalarProduct_dvd a b hb Z.obj) (smooth_restrict a) Λ f
    (scalarProduct_monic a b hb Y'.obj) U h

/-- 定理D.8 の滑らかな群の作用に対する標準アトラス。 -/
def standardTest [Smooth G.X.hom] : Site a :=
  ⟨⟨X.left, regularQuotientObject a (𝟙 X)⟩, smooth_atlas a⟩

/-- 定理D.8 の標準アトラスへの引き戻し。第6章では群の滑らかさは
`frameGroup_smooth` により指定階数と有限ソートから得る。 -/
def scalarAtlasIso [Smooth G.X.hom] :
    ((evaluation (smooth_restrict a) (standardTest a) Λ).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (scalarDescent a b hb Λ U h) ≅
    RootFamily.scalarComplex X.left.toSpecΓ b Λ U h := by
  refine scalarIso a b hb Λ U h (standardTest a) ≪≫ eqToIso ?_
  exact congrArg (fun c => RootFamily.scalarComplex X.left.toSpecΓ c Λ U h)
    (funext fun l => funext fun s => scalar_atlas a (b l s) (hb l s))

end SHIGURE.Diagnostic.Tests
