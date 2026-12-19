import Formal.SHIGURE.Part5.Transport.MarkedProtocolStateMap

/-!
# 構成14.10b　印付き protocol の生の一段階

## Implementation notes

第2章の原始構造を両端に置き、Law 違反も生記録に含める。
印は状態を読む関手での元。状態写像には生成辺や観測との可換性を
まだ要求せず、許容条件として後から課す。
-/

open CategoryTheory
universe u v w m v' w' m'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked

/-- 各端の図式、頂点ごとの状態写像、始点の印。 -/
structure Step {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    (O : Paths V ⥤ C) (P : C ⥤ Type m) where
  /-- 始域での固定観測付き図式。 -/
  src : State O
  /-- 終域での固定観測付き図式。 -/
  dst : State O
  /-- 頂点ごとの状態写像。 -/
  h : ∀ a, src.left.obj a ⟶ dst.left.obj a
  /-- 各始域に保持する状態。 -/
  mark : ∀ a, P.obj (src.left.obj a)

variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {O : Paths V ⥤ C} {P : C ⥤ Type m}
namespace Step

/-- 両端の三族の Law、生成辺についての可換式と観測保存式。 -/
structure Valid (x : Step O P) : Prop where
  /-- 始域の Law。 -/
  src : x.src.Lawful
  /-- 終域の Law。 -/
  dst : x.dst.Lawful
  /-- 生成辺での保存式。 -/
  edge : ∀ {a b : V} (e : a ⟶ b),
    x.src.left.map ((Paths.of V).map e) ≫ x.h _ = x.h _ ≫ x.dst.left.map ((Paths.of V).map e)
  /-- 観測保存式。 -/
  observe : ∀ a, x.h a ≫ x.dst.obs a = x.src.obs a

/-- 生成辺での検査は全経路に十分である。 -/
theorem path {x : Step O P} (h : x.Valid) {a b : Paths V} (f : a ⟶ b) :
    x.src.left.map f ≫ x.h b = x.h a ≫ x.dst.left.map f := by
  induction f with
  | nil => change x.src.left.map (𝟙 _) ≫ _ = _ ≫ x.dst.left.map (𝟙 _)
           rw [h.src.map_id,h.dst.map_id,Category.id_comp,Category.comp_id]
  | @cons b c p e ih =>
    change x.src.left.map (p ≫ (Paths.of V).map e) ≫ _ =
      _ ≫ x.dst.left.map (p ≫ (Paths.of V).map e)
    have he : x.src.left.map ((Paths.of V).map e) ≫ x.h c =
        x.h b ≫ x.dst.left.map ((Paths.of V).map e) := h.edge e
    rw [h.src.map_comp, h.dst.map_comp, Category.assoc, he,
      ← Category.assoc, ih, Category.assoc]

/-- 許容された一段階が定める実際の意味射。 -/
def arrow (x : Step O P) (h : x.Valid) :
    x.src.model h.src ⟶ x.dst.model h.dst :=
  State.realize (show State.Hom x.src x.dst from
    ⟨x.h,fun e => path h e,h.observe⟩) h.src h.dst

/-- 観測値は終域の観測で、像となった印から読み出す。 -/
def value (x : Step O P) (a : Paths V) : P.obj (O.obj a) :=
  P.map (x.dst.obs a) (P.map (x.h a) (x.mark a))

/-- 許容記録では始域の印からも同じ値を得る。 -/
theorem value_src {x : Step O P} (h : x.Valid) (a : Paths V) :
    x.value a = P.map (x.src.obs a) (x.mark a) := by
  rw [← h.observe a,P.map_comp]
  rfl

end Step
end SHIGURE.Transport.Execution.Marked
