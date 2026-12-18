import Formal.SHIGURE.Part5.Transport.ExactValues

/-!
# 構成14.4　固定係数の担体とその元を保つ射

## Implementation notes

係数の表示自体を動かさない。担体が空でも元ごとの条件だけに依存せず、
型の一致も要求する。合成と同型の逆の閉性により値の同定を通じた
可換式からも実現の担体成分の恒等性を取り出せる。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Exact.Values

variable {I : Type u} {a b c : Values I}

/-- 固定係数 sort における担体。 -/
abbrev scalars (a : Values I) (j : I) := a.data.carrier (a.lang.coeff j)

/-- 固定係数上の写像は担体を変えず、各元をそのまま送る。 -/
def Fixes (f : a ⟶ b) : Prop :=
  ∀ j, a.scalars j = b.scalars j ∧ ∀ x, HEq (f.w.onSort (a.lang.coeff j) x) x

/-- 係数の名前との同定を介して元に適用する。 -/
theorem Fixes.apply {f : a ⟶ b} (h : Fixes f) (j : I) {s : a.lang.V.SortType}
    (hs : s = a.lang.coeff j) (x : a.data.carrier s) : HEq (f.w.onSort s x) x := by
  subst s
  exact (h j).2 x

/-- 恒等射は係数に作用しない。 -/
theorem fixes_id (a : Values I) : Fixes (𝟙 a) :=
  fun _ => ⟨rfl,fun x => heq_of_eq (overId_apply (StructureMap.id _) _ x)⟩

/-- 固定係数の恒等性を保つ射の合成。 -/
theorem Fixes.comp {f : a ⟶ b} {g : b ⟶ c} (hf : Fixes f) (hg : Fixes g) :
    Fixes (f ≫ g) := by
  intro j
  refine ⟨(hf j).1.trans (hg j).1, fun x => ?_⟩
  exact (heq_of_eq (overComp_apply f.lang.values g.lang.values f.w g.w _ x)).trans
    ((hg.apply j (f.lang.coeff j) _).trans ((hf j).2 x))

/-- 同型の逆でも係数を固定する。 -/
theorem Fixes.inv (e : a ≅ b) (h : Fixes e.hom) : Fixes e.inv := by
  intro j
  refine ⟨(h j).1.symm, fun x => ?_⟩
  have hi : Fixes (e.inv ≫ e.hom) := e.inv_hom_id.symm ▸ fixes_id b
  have hv := (hi j).2 x
  refine (h.apply j (e.inv.lang.coeff j) _).symm.trans ?_
  exact (heq_of_eq (overComp_apply e.inv.lang.values e.hom.lang.values e.inv.w e.hom.w _ x).symm).trans hv

/-- 底の射に指定した係数の恒等性。 -/
theorem fixes_prescribed {K : I → Type u} {X Y : Base K} (f : X ⟶ Y) :
    Fixes ((prescribed K).map f) :=
  fun j => ⟨(X.fixed j).trans (Y.fixed j).symm,f.scalar j⟩

/-- 構造保存射を値の署名で調べるときも、元の担体写像を検査する。 -/
theorem fixes_read {X Y : Native I} (f : X ⟶ Y) :
    Fixes ((read I).map f) ↔ ∀ j,
      X.model.obj.carrier (X.lang.embed.val.onSort (X.lang.coeff j)) =
        Y.model.obj.carrier (Y.lang.embed.val.onSort (Y.lang.coeff j)) ∧
      ∀ x, HEq (f.state.onSort (X.lang.embed.val.onSort (X.lang.coeff j)) x) x := by
  constructor
  · exact fun h j => ⟨(h j).1,fun x => (restrict_apply f _ x).symm.trans ((h j).2 x)⟩
  · exact fun h j => ⟨(h j).1,fun x => (restrict_apply f _ x).trans ((h j).2 x)⟩

end SHIGURE.Transport.Exact.Values
