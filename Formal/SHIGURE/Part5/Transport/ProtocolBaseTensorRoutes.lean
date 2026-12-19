import Formal.SHIGURE.Part5.Transport.ProtocolBaseInterchange
import Formal.SHIGURE.Part5.Transport.ProtocolBaseTensorComparison

/-!
# 構成14.10b　テンソル方式の条件付き解族の交換式

## Implementation notes

設定14.9 の部分関手の条件を各観測位置で用いる。
指定された端の同定、値と全節での作用を同じ係数変更で比較する。
-/

open CategoryTheory
open scoped TensorProduct
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change.Tensor
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (b : R →+* S)
variable {V L : Type v} [Quiver.{v} V] [Quiver.{v} L] (j : L ⥤q V)
    {O : Paths V ⥤ ModuleCat.{u} R}

variable (d : Probe O (points R)) (r : ∀ i : d.J, Set ((points S).obj ((ModuleCat.extendScalars b).obj (O.obj i.val))))
    (hr : ∀ i : d.J, Set.MapsTo ((mark b).app (O.obj i.val)) (d.region i) (r i))
    (p : EndpointChoice) (a : ModelGroupoid (Over O))

/-- 両固定端の解族で、全ての比較に自然な辺の忘却と係数変更の交換同型。 -/
def solutionIso :
    across (ModuleCat.extendScalars b) (mark b) j d r hr p a ≅
      down (ModuleCat.extendScalars b) (mark b) j d r hr p a :=
  interchange (ModuleCat.extendScalars b) (mark b) j d r hr p a

end SHIGURE.Transport.Execution.Marked.Change.Tensor
