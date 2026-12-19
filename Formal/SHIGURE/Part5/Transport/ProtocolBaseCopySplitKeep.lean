import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopyEnds

/-!
# 構成14.10b　辺を忘れる制限による局所分裂の保存

## Implementation notes

定義4.1 では状態・固定値の操作と観測を同じ被覆上で同時に表示する。
頂点ごとの分裂だけでは操作との整合性を保証できないため、各片の観測付き
図式と二つの自然同型を一つの関手で制限する。構成14.10b では経路圏の
関手に適用し、許容記録の始域と終域でそれぞれ元の被覆を使う。
-/

open AlgebraicGeometry CategoryTheory SHIGURE.Copying
universe u v w v' w'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change.Copy
variable {X Y : Scheme.{u}}

section
variable {I : Type v} [Category.{w} I] {J : Type v'} [Category.{w'} J]
    {O : I ⥤ ZariskiSheaf X} {A : Over O}

/-- 定義4.1 の一つの片の表示を、観測の可換正方形ごと添字関手に沿って制限する。 -/
def Chart.reindex (r : J ⥤ I) {f : Y ⟶ X} (s : Chart A f) :
    Chart ((Over.post ((Functor.whiskeringLeft J I (ZariskiSheaf X)).obj r)).obj A) f where
  values := r ⋙ s.values
  native := (Over.post ((Functor.whiskeringLeft J I (Type u)).obj r)).obj s.native
  state := Functor.isoWhiskerLeft r s.state
  value := Functor.isoWhiskerLeft r s.value
  square a := s.square (r.obj a)

/-- 定義4.1 の局所分裂は、各片の表示を制限すれば任意の添字関手に沿って保たれる。 -/
theorem split_reindex (r : J ⥤ I) (h : split O A) :
    split (r ⋙ O) ((Over.post ((Functor.whiskeringLeft J I (ZariskiSheaf X)).obj r)).obj A) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun i => ?_⟩
  obtain ⟨s⟩ := hC i
  exact ⟨s.reindex r⟩

end

variable {V L : Type v} [Quiver.{v} V] [Quiver.{v} L] {O : Paths V ⥤ ZariskiSheaf X}
    {U : Over X}

/-- 構成14.10b の頂点・辺の選択から誘導される経路圏の関手に分裂の保存を適用する。 -/
theorem split_select (j : L ⥤q V) {A : Over O} (h : split O A) :
    split (paths j ⋙ O) ((select j O).obj A) :=
  split_reindex (paths j) h

/-- 構成14.10b の許容記録の制限では、両端の Law とともに複製実現の条件も保つ。 -/
theorem ends_keep (j : L ⥤q V) {x : Raw O (sections U)} {h : allowed x} (a : ends x h) :
    ends ((restrict j O (sections U)).obj x) (allowed_restrict j h) :=
  ⟨split_select j a.1,split_select j a.2⟩

end SHIGURE.Transport.Execution.Marked.Change.Copy
