import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopySplitPull
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopySplitKeep
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopySplitIso
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopyRoutes

/-!
# 構成14.10b　局所分裂した解族の制限と係数変更

## Implementation notes

被覆の選択は解の成分に加えない。両端が分裂する解の充満部分圏を取り、
構成14.10b の全ての比較を元の関手で送る。
-/

open AlgebraicGeometry CategoryTheory Opposite SHIGURE.Copying
universe u v w t
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change.Copy
variable {X Y Z : Scheme.{u}}
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {V L : Type v} [Quiver.{v} V] [Quiver.{v} L] {O : Paths V ⥤ ZariskiSheaf X}
    {U : Over X} {W : Over Y}
variable (f : Y ⟶ X) (g : (Over.map f).obj W ⟶ U) (j : L ⥤q V)
    (d : Probe O (sections U)) (r : ∀ i : d.J, Set ((sections W).obj ((pull f).obj (O.obj i.val))))
    (hr : ∀ i : d.J, Set.MapsTo ((mark f g).app (O.obj i.val)) (d.region i) (r i))
    (p : EndpointChoice) (a : ModelGroupoid (Over O))

/-- 複製実現の意味圏での制限。 -/
def selectSplit (O : Paths V ⥤ ZariskiSheaf X) :
    (split O).FullSubcategory ⥤ (split (paths j ⋙ O)).FullSubcategory :=
  (split _).lift ((split O).ι ⋙ select j O) fun x => split_select j x.property

/-- 複製実現の意味圏での係数変更。 -/
def modelsSplit (O : Paths V ⥤ ZariskiSheaf X) :
    (split O).FullSubcategory ⥤ (split (O ⋙ pull f)).FullSubcategory :=
  (split _).lift ((split O).ι ⋙ models (pull f) O) fun x => split_pull f x.property

/-- 許容記録の係数変更は両端で分裂を保つ。 -/
theorem ends_send {x : Raw O (sections U)} {h : allowed x} (b : ends x h) :
    ends ((raw (pull f) (mark f g) O).obj x) (valid_send (pull f) (mark f g) h) :=
  ⟨split_pull f b.1,split_pull f b.2⟩

/-- 両端を複製実現に制限した条件付き解族関手。 -/
def keepSolutions :
    (onCopies d p a).FullSubcategory ⥤
      (onCopies (d.keep j) p ((select j O).core.obj a)).FullSubcategory :=
  (onCopies _ _ _).lift ((onCopies d p a).ι ⋙ d.solutions j p a)
    fun x => ends_keep j (x := x.obj.fst.fst.obj) (h := x.obj.fst.fst.property) x.property

/-- 印の逆像による複製解族の係数変更。 -/
def pullSolutions :
    (onCopies d p a).FullSubcategory ⥤
      (onCopies (target (pull f) (sections W) d r) p ((models (pull f) O).core.obj a)).FullSubcategory :=
  (onCopies _ _ _).lift ((onCopies d p a).ι ⋙ Change.solutions (pull f) (mark f g) d r hr p a)
    fun x => ends_send f g (x := x.obj.fst.fst.obj) (h := x.obj.fst.fst.property) x.property

end SHIGURE.Transport.Execution.Marked.Change.Copy
