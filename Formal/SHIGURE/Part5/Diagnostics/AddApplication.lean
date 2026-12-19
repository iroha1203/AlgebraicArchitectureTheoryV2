import Formal.SHIGURE.Part5.Diagnostics.DeformCompose
import Formal.SHIGURE.Part5.Diagnostics.DeformNatural
import Formal.SHIGURE.Part5.Diagnostics.AddSupported
import Formal.SHIGURE.Part5.Diagnostics.AddRename
import Formal.SHIGURE.Part5.Diagnostics.RenameChain

/-!
# 定理16.22　三角形追加と逆パターンでの任意支持の収縮

## Implementation notes

逆パターンから復元した表にもう一度三角形を追加する。名前を戻す収縮との合成を支持制限より先に行い、部分系ごとの付け替えを選ぶことなく全ての包含に同じ式を用いる。
-/

universe u v w
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L : Cells.{u}} {T : Type v} {U : Support K T} {W : Support L T}

namespace Addition
variable (Λ : Type w) [CommRing Λ] (A : Set T)

/-- 定理16.22 の三角形追加の式(16.22a)。元の支持の face 単調性の下で任意の部分集合に制限する。 -/
def visible (e : K.E) (hu : U.FaceMono) :
    Strong (U.visible hu A) ((support e U).visible (mono e U hu) A) Λ :=
  (strong (K := K) e Λ).restrict (strong_supported e Λ U) hu (mono e U hu) A

/-- 定理16.22 の三角形追加の任意支持での双対ホモトピー同値。 -/
def visibleEquiv (e : K.E) (hu : U.FaceMono) :=
  (visible Λ A e hu).pullEquiv

namespace Pattern
variable (p : Pattern W)

/-- 定理16.22 の逆パターンから復元した系と入力の間の強変形収縮。 -/
def strong : Strong p.old L Λ :=
  (Addition.strong p.retained Λ).trans (p.rename.strong Λ)

/-- 定理16.22 の逆パターンの全ての基底像が支持を保つ。 -/
theorem strong_supported : (p.strong Λ).Supported p.oldSupport W :=
  (Addition.strong_supported p.retained Λ p.oldSupport).trans (p.rename.strong_supported Λ)

/-- 定理16.22 の三角形削除での式(16.22a)。入力の face 単調性だけで各支持に制限できる。 -/
def visible (hw : W.FaceMono) :
    Strong (p.oldSupport.visible (p.old_mono hw) A) (W.visible hw A) Λ :=
  (p.strong Λ).restrict (p.strong_supported Λ) (p.old_mono hw) hw A

/-- 定理16.22 の三角形削除での入力から復元先への双対ホモトピー同値。 -/
def visibleEquiv (hw : W.FaceMono) :=
  (p.visible Λ A hw).pullEquiv.symm

end Pattern
end Addition

end SHIGURE.Diagnostic.Deformation
