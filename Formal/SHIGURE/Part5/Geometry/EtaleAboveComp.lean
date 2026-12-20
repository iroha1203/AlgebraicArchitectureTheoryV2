import Formal.SHIGURE.Part5.Geometry.EtaleCompare
import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction

/-!
# 付録D.2　étale 近傍上の基底変更の合成

## Implementation notes

三重の重なりで補題D.1 の比較射を合成するため、二段の引き戻しと合成射による
引き戻しを mathlib の標準同型で結ぶ。両者は異なるファイバー積なので、近傍の
等式を仮定すると任意の基底変更を扱えない。比較射の一致は二つの射影で確かめる。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.SmallEtale

variable {B B' B'' : Scheme.{u}}

/-- 付録D.2 で重なりを順に制限する際の `change` の合成同型。
補題D.1 の任意の基底射二つに対し、étale 性の基底変更安定性から得る。 -/
def changeComp (f : B'' ⟶ B') (g : B' ⟶ B) :
    change (f ≫ g) ≅ change g ⋙ change f :=
  MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) f g

/-- 付録D.2 の `changeComp` から元の étale 近傍への射影を計算する。
任意の二つの基底射について、ファイバー積の標準同型の射影公式を使う。 -/
theorem changeComp_fst_fst (f : B'' ⟶ B') (g : B' ⟶ B) (U : B.Etale) :
    ((Scheme.Etale.forget B'').map ((changeComp f g).hom.app U)).left ≫
      changeFst f ((change g).obj U) ≫ changeFst g U = changeFst (f ≫ g) U :=
  MorphismProperty.Over.pullbackComp_left_fst_fst (P := @Etale) (Q := ⊤) f g U

variable {Z Z' Z'' : Scheme.{u}} {i : Z' ⟶ Z} {j : Z'' ⟶ Z'} {q : Z' ⟶ B'}
  {p : Z ⟶ B} {r : Z'' ⟶ B''} {g : B' ⟶ B} {f : B'' ⟶ B'}

/-- 付録D.2 のコサイクル条件に用いる `compareAbove` の合成則。
`h`, `k` は補題D.1 の二段の基底変更で、外枠 `c` は `k.paste_horiz h` で得られる。 -/
theorem compareAbove_comp (h : IsPullback i q p g) (k : IsPullback j r q f)
    (c : IsPullback (j ≫ i) r p (f ≫ g)) (U : B.Etale) :
    ((Scheme.Etale.forget Z'').map ((change r).map ((changeComp f g).hom.app U))).left ≫
      compareAbove k ((change g).obj U) ≫ compareAbove h U = compareAbove c U := by
  let e : (change (f ≫ g)).obj U ⟶ (change f).obj ((change g).obj U) :=
    (changeComp f g).hom.app U
  apply (change_isPullback p U).hom_ext
  · rw [Category.assoc, Category.assoc, compareAbove_fst, ← Category.assoc (compareAbove k _),
      compareAbove_fst, Category.assoc, ← Category.assoc, ← (change_map_isPullback r e).w,
      Category.assoc,
      changeComp_fst_fst, compareAbove_fst]
  · rw [Category.assoc, Category.assoc, compareAbove_snd, ← Category.assoc (compareAbove k _),
      compareAbove_snd, Category.assoc, ← Category.assoc, compareAbove_snd]
    exact congrArg (· ≫ j ≫ i) (Over.w ((Scheme.Etale.forget Z'').map ((change r).map e)))

end SHIGURE.SmallEtale
