import Formal.SHIGURE.Part5.Spectral.TestRecover
import Formal.SHIGURE.Part5.Spectral.TestChain
import Formal.SHIGURE.Part5.Spectral.SpectrumComplex

/-!
# 定理D.8・16.32　商スタック上へのスペクトル診断の降下

## Implementation notes

試験圏の層条件を全試験上の係数から証明した後、滑らかな試験対象に適用する。
各試験に制限した複体と構成16.31 の複体の同型を、任意の試験射に沿う標準比較と照合する。
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

open SHIGURE.RealizationFamilies SHIGURE.RealizationFamilies.Quotient
open scoped Pseudofunctor.StrongTrans

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
  (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ) [Finite sig.SortType]
  {L S : Type u} [Finite S] {r : L → S → sig.SortType}
  (t : ∀ l s, Spectral.Unary k sig (r l s) (r l s))
  (Λ : Type u) [Ring Λ] [Finite L] {K : Cells.{u}} (U : Support K S) (h : U.FaceMono)
open SHIGURE.SmallEtale
open scoped RootFamily
attribute [local instance] hasSheafifyModule

/-- 定理D.8 の滑らかな試験対象上の支持多項式。 -/
abbrev coefficients (Y : Site (basedAction P rank)) := product P rank t Y.obj

/-- 定理D.8・16.32 の商スタック上の層複体。第6章の有限ソートと指定階数、
構成16.31 の式、有限支持と係数から構成する。 -/
abbrev descended :
    CochainComplex (Sheaf (smoothTopology (basedAction P rank)) (ModuleCat.{u+1} Λ)) ℤ :=
  complex (coefficients P rank t) (fun f => product_map P rank t f.hom)
    (fun Y => product_dvd P rank t Y.obj) (smooth_restrict (basedAction P rank)) Λ U h

/-- 定理D.8 の降下複体を試験スキームに制限すると、定理6.7 で得る実現の
構成16.31 の小 étale 層複体と同型になる。 -/
def descendedIso (Y : Site (basedAction P rank)) :
    ((evaluation (smooth_restrict (basedAction P rank)) Y Λ).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (descended P rank t Λ U h) ≅
    Spectral.complex t (unpack (data P rank Y.obj)) Λ U h :=
  complexIso (coefficients P rank t) (fun f => product_map P rank t f.hom)
    (fun Z => product_dvd P rank t Z.obj) (smooth_restrict (basedAction P rank)) Λ Y U h

/-- 定理D.8 の試験射に沿う降下複体の切断の制限と補題D.6 の基底変更同型との整合。
モニック性と係数の自然性は構成16.31 の原始式から得る。 -/
theorem descendedIso_compare {X Y : Site (basedAction P rank)} (f : X ⟶ Y) :
    (NatTrans.mapHomologicalComplex
      (evaluationChange (smooth_restrict (basedAction P rank)) Λ f) (ComplexShape.up ℤ)).app
      (descended P rank t Λ U h) ≫ (descendedIso P rank t Λ U h X).hom =
    ((backward f.hom.base Λ).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (descendedIso P rank t Λ U h Y).hom ≫
        (RootFamily.changeComplexIso (product P rank t Y.obj) (product P rank t X.obj)
          (product_dvd P rank t Y.obj) (product_dvd P rank t X.obj)
          f.hom.base.appTop.hom f.hom.base (Scheme.toSpecΓ_naturality f.hom.base).symm
          (product_map P rank t f.hom) (product_monic P rank t Y.obj) Λ U h).hom :=
  complexIso_compare (coefficients P rank t) (fun g => product_map P rank t g.hom)
    (fun Z => product_dvd P rank t Z.obj) (smooth_restrict (basedAction P rank)) Λ f
    (product_monic P rank t Y.obj) U h

end SHIGURE.Diagnostic.Tests
