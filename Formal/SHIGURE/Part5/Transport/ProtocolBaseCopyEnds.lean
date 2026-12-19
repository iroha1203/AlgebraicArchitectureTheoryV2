import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopySplit
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopyProtocol

/-!
# 構成14.10b　複製方式の解と規則

## Implementation notes

構成14.10b の主要記録の両端が複製実現に属することを検査する。
補助記録は元の生記録のまま全て保持し、比較射にも全節の同定を要求する。
-/

open AlgebraicGeometry CategoryTheory Opposite SHIGURE.Copying
universe u v w t
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change.Copy
variable {X Y Z : Scheme.{u}}
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {V L : Type v} [Quiver.{v} V] [Quiver.{v} L] {O : Paths V ⥤ ZariskiSheaf X}
    {U : Over X} {W : Over Y}

/-- Law を満たす主成分の両端が局所分裂する条件。 -/
def ends (x : Raw O (sections U)) (h : allowed x) : Prop :=
  split O (x.main.src.model h.src) ∧ split O (x.main.dst.model h.dst)

/-- 任意の複製実現と印から作った恒等記録は両端で分裂する。 -/
theorem ends_unit (s : Start O (sections U)) (hs : split O s.1) :
    ends (unit s) (allowed_unit s) := ⟨hs,hs⟩

/-- 適合する記録の合成では第一の始域と第二の終域を用いる。 -/
theorem ends_compose {x y : Raw O (sections U)} (h : Fits x y)
    {hx : allowed x} {hy : allowed y} (a : ends x hx) (b : ends y hy) :
    ends (compose x y h) (allowed_compose h hx hy) := ⟨a.1,b.2⟩

/-- 観測値と固定同定を持つ解のうち、両端とも複製実現であるもの。 -/
def onCopies (d : Probe O (sections U)) (p : EndpointChoice) (a : ModelGroupoid (Over O)) :
    ObjectProperty (d.Sol p a) :=
  fun x => ends x.fst.fst.obj x.fst.fst.property

end SHIGURE.Transport.Execution.Marked.Change.Copy
