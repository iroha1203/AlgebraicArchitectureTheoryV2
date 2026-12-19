import Formal.SHIGURE.Part5.Diagnostics.GlueMap

/-!
# 定理16.24・16.25　単一の Law 値成分とそのセル系

## Implementation notes

定理16.25 末尾の成分別適用では、式 (16.24a) の各領域で一つのラベルを読む。
各次数の加群の同型だけでは微分との可換性が残るため、定義16.1 の三項で
評価による同型を組み、`Three.functor` で整数次数へ移す。比較との可換性も
この三項で判定できる。係数は定義16.1 の可換環で足りる。
-/

open CategoryTheory
universe u v w r
noncomputable section
namespace SHIGURE.Diagnostic.Gluing.Area

variable {K M : Cells.{u}} {T : Type v} {U : Type w}
    (P : Area K T Unit) (Q : Area M U Unit) (Λ : Type r) [CommRing Λ]

/-- 定理16.25 の成分別適用に使う複体同型。定義16.1 の可視セル系と係数から
得た二つの微分は共に、唯一のラベルでの評価と可換する。 -/
def unitIso : P.complex Λ ≅ (P.cells ()).cochains Λ :=
  Three.functor.mapIso (ShortComplex.isoMk
    (S₁ := Family.short P.cells Λ) (S₂ := (P.cells ()).short Λ)
    (LinearEquiv.piUnique Λ fun l => (P.cells l).V → Λ).toModuleIso
    (LinearEquiv.piUnique Λ fun l => (P.cells l).E → Λ).toModuleIso
    (LinearEquiv.piUnique Λ fun l => (P.cells l).F → Λ).toModuleIso
    rfl rfl)

/-- 定理16.24 の各領域で `unitIso` を定義16.1 の頂点関数に適用する式。 -/
theorem unitIso_hom_f_zero_apply (x : Family.C0 P.cells Λ) :
    (P.unitIso Λ).hom.f 0 x = x () := rfl

/-- 定理16.24 の各領域で `unitIso` を定義16.1 の辺関数に適用する式。 -/
theorem unitIso_hom_f_one_apply (x : Family.C1 P.cells Λ) :
    (P.unitIso Λ).hom.f 1 x = x () := rfl

/-- 定理16.24 の各領域で `unitIso` を定義16.1 の面関数に適用する式。 -/
theorem unitIso_hom_f_two_apply (x : Family.C2 P.cells Λ) :
    (P.unitIso Λ).hom.f 2 x = x () := rfl

/-- 定理16.24 の制限と比較に対する `unitIso` の自然性。命題16.2 のセルの
適合性、支持とラベル条件の保存から作る比較を、単一成分の比較と同定する。 -/
theorem unitIso_naturality (m : CellMap K M) (ρ : T → U)
    (hm : m.Compatible) (hs : m.MapsSupport ρ P.support Q.support)
    (hv : ∀ l, Set.MapsTo ρ (P.values l) (Q.values l)) :
    P.map Q Λ m ρ hm hs hv ≫ (P.unitIso Λ).hom =
      (Q.unitIso Λ).hom ≫ Three.map (P.component Q Λ m ρ hm hs hv ()) :=
  Three.hom_ext rfl rfl rfl

end SHIGURE.Diagnostic.Gluing.Area
