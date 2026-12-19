import Formal.SHIGURE.Part5.Transport.MarkedProtocolKeep

/-!
# 構成14.10b　比較射による許容条件と評価の不変性

## Implementation notes

固定観測上で両端の同型に沿って意味射を移し、自然性と観測保存式を
その成分から取り出す。評価には許容性を使わず、比較の可換式と印の
対応を直接使うことで、生記録の全体を扱う。
-/

open CategoryTheory
universe u v w m
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Step

variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {O : Paths V ⥤ C} {P : C ⥤ Type m}
    {x y : Step O P}

/-- 構成14.10b の許容条件を、状態写像を成分とする意味射から復元する。 -/
theorem valid_of_arrow (hs : x.src.Lawful) (ht : x.dst.Lawful)
    (g : x.src.model hs ⟶ x.dst.model ht) (hg : ∀ a, g.left.app a = x.h a) :
    x.Valid := by
  refine ⟨hs,ht,?_,?_⟩
  · intro a b e
    rw [← hg, ← hg]
    exact g.left.naturality ((Paths.of V).map e)
  · intro a
    rw [← hg]
    exact NatTrans.congr_app (Over.w g) a

/-- 構成14.10b の比較の可換式から、移した意味射の成分を同定する。 -/
theorem valid_of_comparison (f : x ⟶ y) (hx : x.Valid) : y.Valid := by
  have hs := State.transfer f.left hx.src
  have ht := State.transfer f.right hx.dst
  apply valid_of_arrow hs ht
    (State.realize f.left.inv hs hx.src ≫ x.arrow hx ≫ State.realize f.right.hom hx.dst ht)
  intro a
  change f.left.inv.app a ≫ x.h a ≫ f.right.hom.app a = y.h a
  rw [f.square]
  exact (Comparison.atVertex f.left a).inv_hom_id_assoc (y.h a)

/-- 構成14.10b の許容条件は生記録の比較とその逆で保たれる。 -/
theorem valid_iff (f : x ⟶ y) : x.Valid ↔ y.Valid :=
  ⟨valid_of_comparison f, valid_of_comparison (inv f)⟩

/-- 構成14.10b の両端の同型と許容記録の意味射が作る可換正方形。 -/
theorem arrow_comm (f : x ⟶ y) (hx : x.Valid) (hy : y.Valid) :
    x.arrow hx ≫ State.realize f.right.hom hx.dst hy.dst =
      State.realize f.left.hom hx.src hy.src ≫ y.arrow hy := by
  apply Over.OverMorphism.ext
  apply NatTrans.ext
  exact funext f.square

/-- 構成14.10b の生記録の比較は印の像を対応させ、各頂点の観測値を保つ。 -/
theorem value_eq (f : x ⟶ y) (a : Paths V) : x.value a = y.value a := by
  have obs : f.right.hom.app a ≫ y.dst.obs a = x.dst.obs a :=
    f.right.hom.over a
  change P.map (x.dst.obs a) (P.map (x.h a) (x.mark a)) =
    P.map (y.dst.obs a) (P.map (y.h a) (y.mark a))
  rw [← f.points a, ← FunctorToTypes.map_comp_apply P (f.left.hom.app a),
    ← f.square a, ← FunctorToTypes.map_comp_apply P _ (y.dst.obs a),
    Category.assoc, obs, FunctorToTypes.map_comp_apply]

end SHIGURE.Transport.Execution.Marked.Step
