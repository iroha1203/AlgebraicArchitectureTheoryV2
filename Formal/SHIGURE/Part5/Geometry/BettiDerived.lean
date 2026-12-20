import Formal.SHIGURE.Part5.Geometry.BettiExact
import Formal.SHIGURE.Part5.Geometry.BettiLocal
import Formal.SHIGURE.Part5.Geometry.BettiRestrict

/-!
# 補題D.4　局所代表の導来同型を茎に移す

## Implementation notes

構造層の茎は開埋め込みで同型になる。この同型で係数を制限して
元のスキームの局所環を固定する。完全関手で導来同型を移した後に剰余体で
特殊化するので、剰余体への準同型の平坦性を使わない。
-/

open CategoryTheory AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Betti

variable {X Y : Scheme.{u}}
open CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

/-- 補題D.4 の任意の加群層複体の茎。 -/
abbrev stalkComplex (x : X) (E : CochainComplex X.Modules ℤ) :=
  ((moduleStalk x).mapHomologicalComplex (ComplexShape.up ℤ)).obj E

/-- 補題D.4 の近傍での導来同型を完全な関手で移す補題。 -/
private def moveIso {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {P Q : CochainComplex C ℤ} (e : DerivedCategory.Q.obj P ≅ DerivedCategory.Q.obj Q) :
    DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≅
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q) :=
  F.mapDerivedCategoryFactors.symm.app P ≪≫ F.mapDerivedCategory.mapIso e ≪≫
    F.mapDerivedCategoryFactors.app Q

/-- 補題D.4 で制限後の茎を一段ずつ取るための複体上の同型。 -/
private def compare {C D H : Type (u+1)} [Category.{u} C] [Category.{u} D] [Category.{u} H]
    [Abelian C] [Abelian D] [Abelian H]
    (F : C ⥤ D) (G : D ⥤ H) (J : C ⥤ H) [F.Additive] [G.Additive] [J.Additive]
    (e : F ⋙ G ≅ J) (E : CochainComplex C ℤ) :
    (J.mapHomologicalComplex (ComplexShape.up ℤ)).obj E ≅
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj E) :=
  (NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)).symm.app E

/-- 補題D.4 の局所代表の茎と元の複体の茎の導来同型。局所代表との同型は
擬連接性の定義から得る。 -/
def stalkDerivedIso (E : CochainComplex X.Modules ℤ) (U : X.Opens) (x : U.toScheme)
    (P : CochainComplex U.toScheme.Modules ℤ)
    (e : DerivedCategory.Q.obj (onOpen E U) ≅ DerivedCategory.Q.obj P) :
    DerivedCategory.Q.obj (stalkComplex (U.ι x) E) ≅
      DerivedCategory.Q.obj
        (((moduleStalk x ⋙ ModuleCat.restrictScalars (U.ι.stalkMap x).hom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P) := by
  let F := ModuleCat.restrictScalars.{u} (U.ι.stalkMap x).hom
  haveI : F.IsEquivalence :=
    ModuleCat.restrictScalars_isEquivalence_of_ringEquiv
      (asIso (U.ι.stalkMap x)).commRingCatIsoToRingEquiv
  let j := compare (Scheme.Modules.restrictFunctor U.ι) (moduleStalk x ⋙ F)
    (moduleStalk (U.ι x)) (restrictStalkIso U.ι x) E
  exact DerivedCategory.Q.mapIso j ≪≫ moveIso (moduleStalk x ⋙ F) e

end SHIGURE.Diagnostic.Betti
