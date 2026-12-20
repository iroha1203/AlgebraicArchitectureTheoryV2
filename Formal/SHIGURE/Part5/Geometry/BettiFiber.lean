import Formal.SHIGURE.Part5.Geometry.BettiDerived
import Formal.SHIGURE.Part5.Geometry.BettiProjective
import Formal.SHIGURE.Part5.Geometry.BettiSpecialize
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalProjective
import Mathlib.AlgebraicGeometry.ResidueField

/-!
# 補題D.4　局所環上の導来ファイバーと代表の独立性

## Implementation notes

擬連接性から各点で茎の K 射影代表を得て剰余体とテンソル積を取る。
剰余体への移行が導来同型を保つとは限らないので、第4部の射影代表の比較で
ホモトピー同値に持ち上げてからテンソル積に移す。
-/

open CategoryTheory AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Betti

variable {X : Scheme.{u}}
attribute [local instance] HasDerivedCategory.standard
open scoped SHIGURE.Diagnostic.Input
variable {E : CochainComplex X.Modules ℤ} (h : PseudoCoherent E) (x : X)

include h in
/-- 補題D.4 の茎には近傍の局所自由表示から K 射影代表が存在する。 -/
theorem exists_projective :
    ∃ P : CochainComplex (ModuleCat.{u} (X.presheaf.stalk x)) ℤ,
      P.IsKProjective ∧ Nonempty (DerivedCategory.Q.obj (stalkComplex x E) ≅
        DerivedCategory.Q.obj P) := by
  obtain ⟨U, hx, P, b, hb, hP, ⟨e⟩⟩ := h x
  let y : U.toScheme := ⟨x, hx⟩
  exact ⟨localModel U.ι y P, isKProjective_localModel U.ι y P b hb hP,
    ⟨stalkDerivedIso E U y P e⟩⟩

/-- 補題D.4 の任意の点で固定する K 射影代表。 -/
def representative := (exists_projective h x).choose

/-- 補題D.4 の選んだ代表の K 射影性。 -/
instance representative_isKProjective : (representative h x).IsKProjective :=
  (exists_projective h x).choose_spec.1

/-- 補題D.4 の選んだ代表と元の複体の茎の導来同型。 -/
def representativeIso :
    DerivedCategory.Q.obj (stalkComplex x E) ≅ DerivedCategory.Q.obj (representative h x) :=
  (exists_projective h x).choose_spec.2.some

/-- 補題D.4 の導来ファイバー。剰余体への係数変更を K 射影代表に施す。 -/
abbrev derivedFiber : CochainComplex (ModuleCat.{u} (X.residueField x)) ℤ :=
  ((ModuleCat.extendScalars (X.residue x).hom).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj (representative h x)

/-- 補題D.4 の一次 Betti 数。 -/
def betti := Module.finrank (X.residueField x) ((derivedFiber h x).homology 1)

/-- 補題D.4 の任意の K 射影代表から計算した導来ファイバーとのホモトピー同値。
局所表示には擬連接性と開埋め込みの茎の同型から仮定を供給する。 -/
def fiberComparison (P : CochainComplex (ModuleCat.{u} (X.presheaf.stalk x)) ℤ)
    [P.IsKProjective] (e : DerivedCategory.Q.obj (stalkComplex x E) ≅ DerivedCategory.Q.obj P) :
    HomotopyEquiv (derivedFiber h x)
      (((ModuleCat.extendScalars (X.residue x).hom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P) :=
  (ModuleCat.extendScalars (X.residue x).hom).mapHomotopyEquiv
    (HomotopyCategory.homotopyEquivOfIso
      (SHIGURE.Universal.projectiveIso ((representativeIso h x).symm ≪≫ e)))

/-- 補題D.4 の一次次元を任意の K 射影代表から計算できる。 -/
theorem betti_eq (P : CochainComplex (ModuleCat.{u} (X.presheaf.stalk x)) ℤ)
    [P.IsKProjective] (e : DerivedCategory.Q.obj (stalkComplex x E) ≅ DerivedCategory.Q.obj P) :
    betti h x = Module.finrank (X.residueField x)
      ((((ModuleCat.extendScalars (X.residue x).hom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P).homology 1) :=
  ((fiberComparison h x P e).toHomologyIso 1).toLinearEquiv.finrank_eq

end SHIGURE.Diagnostic.Betti
