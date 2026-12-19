import Formal.SHIGURE.Part5.Transport.MarkedProtocolJoin
import Formal.SHIGURE.Part5.Transport.MarkedProtocolInvariant

/-!
# 構成14.10b　恒等と合成による許容条件と観測値の保存

## Implementation notes

中間図式の同一性を固定観測上の射に変換し、その頂点成分を `middle` と照合する。
これにより辺ごとに合成の可換式を組み直す手間を省き、意味圏での合成から
許容性を直接導く。観測値の計算では印の一致と観測保存の役割を分ける。
-/

open CategoryTheory
universe u v w m
noncomputable section
namespace SHIGURE.Transport.Execution.Marked

variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {O : Paths V ⥤ C} {P : C ⥤ Type m}

/-- 構成14.10b の恒等規則は任意の初期図式と印から許容記録を作る。 -/
theorem allowed_unit (s : Start O P) : allowed (unit s) :=
  Step.valid_of_arrow (x := (unit s).main) (State.lawful s.1) (State.lawful s.1)
    (𝟙 s.1) (fun _ => rfl)

/-- 構成14.10b の恒等記録から取り出す意味射は指定した図式の恒等射である。 -/
theorem arrow_unit (s : Start O P) :
    (unit s).main.arrow (allowed_unit s) = 𝟙 s.1 :=
  Over.OverMorphism.ext rfl

/-- 同じ生の中間図式から回復した二つの図式の同一性。 -/
theorem same_model {A B : State O} (p : A = B) (ha : A.Lawful) (hb : B.Lawful) :
    A.model ha = B.model hb := by
  cases p
  rfl

/-- 構成14.10b の `middle` を中間図式の同定の頂点成分として計算する。 -/
theorem middle_eq_app {A B : State O} (p : A = B)
    (ha : A.Lawful) (hb : B.Lawful) (a : Paths V) :
    middle p a = (eqToHom (same_model p ha hb)).left.app a := by
  cases p
  rfl

/-- 観測の成分は生の中間図式の同一性に沿って移る。 -/
theorem middle_obs {A B : State O} (p : A = B) (a : Paths V) :
    middle p a ≫ B.obs a = A.obs a := by
  cases p
  exact Category.id_comp _

variable {x y : Raw O P}

/-- 構成14.10b の合成規則の主成分を、許容された両段の意味射と
中間図式の同定を順に合成した射の成分と照合する。 -/
theorem compose_components (h : Fits x y) (hx : allowed x) (hy : allowed y) :
    (compose x y h).main.h =
      (x.main.arrow hx ≫ eqToHom (same_model h.same hx.dst hy.src) ≫ y.main.arrow hy).left.app := by
  funext a
  change x.main.h a ≫ middle h.same a ≫ y.main.h a =
    x.main.h a ≫ (eqToHom (same_model h.same hx.dst hy.src)).left.app a ≫ y.main.h a
  rw [middle_eq_app _ hx.dst hy.src]

/-- 構成14.10b の適用域に属する二つの許容記録の合成は許容される。 -/
theorem allowed_compose (h : Fits x y) (hx : allowed x) (hy : allowed y) :
    allowed (compose x y h) :=
  Step.valid_of_arrow (x := (compose x y h).main) hx.src hy.dst
    (x.main.arrow hx ≫ eqToHom (same_model h.same hx.dst hy.src) ≫ y.main.arrow hy)
    (congrFun (compose_components h hx hy).symm)

/-- 構成14.10b の許容記録の合成を中間図式の同定を含む意味圏の合成へ送る。 -/
theorem arrow_compose (h : Fits x y) (hx : allowed x) (hy : allowed y) :
    (compose x y h).main.arrow (allowed_compose h hx hy) =
      x.main.arrow hx ≫ eqToHom (same_model h.same hx.dst hy.src) ≫ y.main.arrow hy :=
  Over.OverMorphism.ext (NatTrans.ext (compose_components h hx hy))

/-- 構成14.10b の合成では、印の適合だけで第二段と同じ観測値を得る。 -/
theorem value_compose_second (h : Fits x y) (a : Paths V) :
    (compose x y h).main.value a = y.main.value a := by
  change P.map (y.main.dst.obs a)
    (P.map (x.main.h a ≫ middle h.same a ≫ y.main.h a) (x.main.mark a)) = _
  rw [FunctorToTypes.map_comp_apply, FunctorToTypes.map_comp_apply, h.next a]
  rfl

/-- 構成14.10b の観測値保存。印が適合し、第二段が許容されれば、
合成後にも第一段の各頂点での評価条件をそのまま使える。 -/
theorem value_compose_first (h : Fits x y) (hy : allowed y) (a : Paths V) :
    (compose x y h).main.value a = x.main.value a := by
  have obs : middle h.same a ≫ y.main.src.obs a = x.main.dst.obs a := by
    exact middle_obs h.same a
  rw [value_compose_second h, Step.value_src (x := y.main) hy, ← h.next a,
    ← FunctorToTypes.map_comp_apply, obs]
  rfl

end SHIGURE.Transport.Execution.Marked
