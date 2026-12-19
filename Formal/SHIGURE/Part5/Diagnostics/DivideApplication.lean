import Formal.SHIGURE.Part5.Diagnostics.DivideSupported
import Formal.SHIGURE.Part5.Diagnostics.DivideRename
import Formal.SHIGURE.Part5.Diagnostics.DeformCompose
import Formal.SHIGURE.Part5.Diagnostics.RenameChain

/-!
# 定理16.22　辺分割の復元と任意支持での収縮

## Implementation notes

復元した辺で改めて分割を行い、元の名前に戻す収縮を合成する。支持を制限する前にこの合成を行うので、見えない追加セルの取り扱いが部分集合によって変わることはない。
-/

universe u v w
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L : Cells.{u}} {T : Type v} {U : Support K T} {W : Support L T}
namespace Division
open scoped Classical
variable {O : Type w}

namespace Pattern
variable (p : Pattern W O)

variable (Λ : Type*) [CommRing Λ]

/-- 定理16.22 の逆パターンでの収縮。入力表から復元した系への写像を持つ。 -/
def strong : Strong p.old L Λ :=
  (Division.strong (K := p.old) none Λ).trans (p.rename.strong Λ)

/-- 定理16.22 の辺分割の逆向きでは元の表の単調性から支持条件が従う。 -/
theorem strong_supported (hw : W.FaceMono) :
    (p.strong Λ).Supported p.oldSupport W :=
  (Division.strong_supported (K := p.old) none Λ p.oldSupport (p.old_mono hw)).trans
    (p.rename.strong_supported Λ)

/-- 定理16.22 の復元から得た式(16.22a)を入力表の任意の支持部分系に制限する。 -/
def visible (hw : W.FaceMono) (A : Set T) :
    Strong (p.oldSupport.visible (p.old_mono hw) A) (W.visible hw A) Λ :=
  (p.strong Λ).restrict (p.strong_supported Λ hw) (p.old_mono hw) hw A

/-- 定理16.22 の辺分割の逆パターンから得る入力側から復元先への双対ホモトピー同値。 -/
def visibleEquiv (hw : W.FaceMono) (A : Set T) :=
  (p.visible Λ hw A).pullEquiv.symm

end Pattern
end Division

end SHIGURE.Diagnostic.Deformation
