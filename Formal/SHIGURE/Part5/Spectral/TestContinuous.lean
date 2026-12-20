import Formal.SHIGURE.Part5.Spectral.TestCompatible
import Formal.SHIGURE.Part5.Spectral.TestPreserves
import Formal.SHIGURE.Part5.Geometry.EtaleAdditive

/-!
# 定理D.8・16.32　各試験スキームへの層の制限

## Implementation notes

小 étale site への制限を前合成で計算する。小 site の終対象が試験圏の終対象に
なることは要求せず、被覆と整合性の保存を合わせて連続性を得る。
加法性は層射の成分ごとの和から従い、第16章の微分にも同じ関手を適用できる。
-/

open CategoryTheory CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry SHIGURE.SmallEtale
noncomputable section
universe u w
namespace SHIGURE.Diagnostic.Tests

variable {G : SchemePF.{u}} {P : ObjectProperty (CoGrothendieck G)}
  (stable : ∀ (Y : P.FullSubcategory) (U : Y.obj.base.Etale),
    P (CoGrothendieck.domainCartesianLift Y.obj.fiber (overBase U).hom))
  (Y : P.FullSubcategory) (U : Y.obj.base.Etale)

/-- 定理D.8 の小 site から試験圏への連続性。制限に安定な試験対象を使う。 -/
scoped instance localSite_continuous :
    Functor.IsContinuous.{w} (localSite stable Y) Y.obj.base.smallEtaleTopology
      (topology stable) :=
  Functor.isContinuous_of_coverPreserving (localSite_compatiblePreserving stable Y)
    (localSite_coverPreserving stable Y)

variable (Λ : Type u) [Ring Λ]

/-- 定理D.8 の試験スキームへの制限。係数は本文の診断係数環。 -/
abbrev evaluation :=
  (localSite stable Y).sheafPushforwardContinuous (ModuleCat.{u+1} Λ)
    Y.obj.base.smallEtaleTopology (topology stable)

/-- 定理D.8 の試験スキームへの制限は微分に現れる和を保つ。 -/
scoped instance evaluation_additive : (evaluation stable Y Λ).Additive where
  map_add := by intros; rfl

end SHIGURE.Diagnostic.Tests
