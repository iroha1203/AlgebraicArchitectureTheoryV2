import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopyEnds

/-!
# 構成14.10b　観測付き図式の同型と複製実現の比較

## Implementation notes

定義4.1 の被覆、各片の元のモデル、固定値の表示を保ち、状態の表示に
逆同型の引き戻しを前合成する。頂点ごとに独立な表示を選ぶと、操作との
整合性を失うため、図式の自然同型を使う。指定部分図式の固定同定も扱えるよう、
局所分裂の不変性は任意の添字圏について示す。
-/

open AlgebraicGeometry CategoryTheory SHIGURE.Copying
universe u v w t
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change.Copy
variable {X Y : Scheme.{u}}

section Diagram
variable {I : Type v} [Category.{w} I] {O : I ⥤ ZariskiSheaf X} {A B : Over O}

/-- 定義4.1 の各片の表示を観測付き図式の同型に沿って移す。
観測の可換性には逆射が同じ固定値対象上の射であることを使う。 -/
def Chart.ofIso {f : Y ⟶ X} (c : Chart A f) (e : A ≅ B) : Chart B f where
  values := c.values
  native := c.native
  state := Functor.isoWhiskerRight ((Over.forget O).mapIso e.symm) (pull f) ≪≫ c.state
  value := c.value
  square a := by
    have h : e.inv.left.app a ≫ A.hom.app a = B.hom.app a :=
      NatTrans.congr_app (Over.w e.inv) a
    change (pull f).map (B.hom.app a) ≫ c.value.hom.app a =
      ((pull f).map (e.inv.left.app a) ≫ c.state.hom.app a) ≫
        (labels Y).map (c.native.hom.app a)
    rw [← h, Functor.map_comp, Category.assoc, c.square, Category.assoc]

/-- 定義4.1 の複製実現は同じ被覆上で同型に沿って閉じる。 -/
instance split_isClosedUnderIsomorphisms (O : I ⥤ ZariskiSheaf X) :
    (split O).IsClosedUnderIsomorphisms where
  of_iso e h := by
    obtain ⟨C, hc⟩ := h
    exact ⟨C, fun i => (hc i).map fun c => c.ofIso e⟩

/-- 構成14.10b の比較と固定同定に共通の補題。観測を保つ同型は
局所分裂を保存し、逆同型によって反映する。 -/
theorem split_iff_of_iso (e : A ≅ B) : split O A ↔ split O B :=
  (split O).prop_iff_of_iso e

end Diagram

open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {V : Type v} [Quiver.{v} V] {O : Paths V ⥤ ZariskiSheaf X} {U : Over X}

/-- 構成14.10b の任意の許容記録の比較から両端の構造同型を取り出すと、
補助記録の形にかかわらず複製実現である条件が一致する。 -/
theorem ends_iff_of_comparison {x y : Admitted O (sections U)} (f : x ⟶ y) :
    ends x.obj x.property ↔ ends y.obj y.property :=
  let a := (main O (sections U)).map f
  and_congr
    (split_iff_of_iso (State.realizeIso a.left (valid x).src (valid y).src))
    (split_iff_of_iso (State.realizeIso a.right (valid x).dst (valid y).dst))

/-- 構成14.10b の解の比較を許容記録へ射影すると、両端の分裂条件を
保つので、複製方式の解も全ての比較で閉じる。 -/
theorem onCopies_iff_of_comparison {d : Probe O (sections U)} {p : EndpointChoice}
    {a : ModelGroupoid (Over O)} {x y : d.Sol p a} (f : x ⟶ y) :
    onCopies d p a x ↔ onCopies d p a y :=
  ends_iff_of_comparison (O := O) (U := U) ((d.forget p a).map f)

/-- 構成14.10b で追加した部分図式の固定同定は、指定された側から
取り出した図式と固定図式の局所分裂を同値にする。 -/
theorem split_iff_fixed {I : Type t} [Category.{w} I] {i : I ⥤ Paths V}
    {s : EndpointChoice} {Z : Over (i ⋙ O)} (x : Fixed O (sections U) s i Z) :
    split (i ⋙ O) ((diagram O (sections U) s i).obj x.fst) ↔ split (i ⋙ O) Z :=
  split_iff_of_iso x.iso

end SHIGURE.Transport.Execution.Marked.Change.Copy
