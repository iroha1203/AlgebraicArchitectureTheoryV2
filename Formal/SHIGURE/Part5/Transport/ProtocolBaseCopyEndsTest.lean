import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopyNonsplit
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopyEnds

/-!
# 構成14.10b　複製方式の解を選別する例

## Implementation notes

同じ実係数・複素テストで恒等観測と恒等記録を用い、値条件を全体に取る。
定数実現と複素スペクトルの表現層は、許容条件をともに満たし、分裂条件で区別される。
-/

open AlgebraicGeometry CategoryTheory Opposite SHIGURE.Copying
universe u v w t
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change.Copy
variable {X Y Z : Scheme.{u}}
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {V L : Type v} [Quiver.{v} V] [Quiver.{v} L] {O : Paths V ⥤ ZariskiSheaf X}
    {U : Over X} {W : Over Y}

namespace RealTest
variable (A : ZariskiSheaf base) (x : (sections probe).obj A)

/-- 全ての値を認める。 -/
def allValues : Probe (Loop.obs A) (sections probe) := ⟨Set.univ,fun _ => Set.univ⟩

/-- 同じ印を恒等記録につけた始域固定解。 -/
def witnessAt : (allValues A).Sol .source ⟨diagram A⟩ :=
  let s : Start (Loop.obs A) (sections probe) := ⟨diagram A,fun _ => x⟩
  conditionalFiberObj _ _ _ _ ⟨unit s,allowed_unit s⟩ (Iso.refl _)
    ⟨(allValues A).measure (unit s),fun _ => trivial⟩ rfl

/-- 二点の定数実現の解は両端の分裂を満たす。 -/
theorem positive :
    onCopies (allValues (constantCarrier base Bool)) .source ⟨diagram _⟩
      (witnessAt _ (LocallyConstant.const probe.left false)) :=
  ends_unit (O := Loop.obs (constantCarrier base Bool)) (U := probe)
    ⟨diagram _,fun _ => LocallyConstant.const probe.left false⟩
    (constant_split (X := base) (N := Loop.obs Bool) (Over.mk (𝟙 _)))

/-- 表現層の恒等記録の解は分裂を満たさない。 -/
theorem negative :
    ¬ onCopies (allValues (relativePoints base probe)) .source ⟨diagram _⟩
      (witnessAt _ ((relativePointsEquiv base probe probe).symm (𝟙 _))) :=
  fun h => failure h.2

end RealTest

end SHIGURE.Transport.Execution.Marked.Change.Copy
