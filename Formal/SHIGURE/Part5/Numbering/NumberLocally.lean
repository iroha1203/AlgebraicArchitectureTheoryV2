import Mathlib.Algebra.Module.ULift
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# 命題D.9・定理16.32　番号付け後の局所定数関数の読み取り

## Implementation notes

番号付け被覆上の各 étale 試験スキームの台を `X`、根の引き戻しの台を `Y` とする。
開切断による分割だけを使うと、試験スキームの連結性を仮定せずに逆写像を作れる。
座標ごとの局所定数関数の族は `LocallyConstant.unflip` で一つの関数にまとめる。
この形は `I → Λ` を係数とする定数層の切断に直接対応し、`ULift` の位置は
付録 D.1 の順像と加群値定数層に合わせている。
-/

noncomputable section
universe u v
namespace SHIGURE.Diagnostic.Numbering

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {I : Type v}
  (Λ : Type u) (p : C(Y, X)) (s : I → C(X, Y))
  (hs : ∀ i x, p (s i x) = x) (ho : ∀ i, IsOpenMap (s i))
  (h : ∀ y : Y, ∃! i, y ∈ Set.range (s i))

include hs ho h in
/-- 命題D.9 の読み取りの逆方向。番号付け後の切断の開性と像の分割から、
指定された座標値を持つ局所定数関数を構成する。 -/
private theorem exists_assembly (g : LocallyConstant X (ULift.{u+1} (I → Λ))) :
    ∃ f : LocallyConstant Y (ULift.{u+1} Λ), ∀ i x, (f (s i x)).down = (g x).down i := by
  let index (y : Y) := Classical.choose (h y).exists
  have hi (i : I) (x : X) : index (s i x) = i :=
    (h (s i x)).unique (Classical.choose_spec (h (s i x)).exists) ⟨x, rfl⟩
  let f : Y → ULift.{u+1} Λ := fun y => ⟨(g (p y)).down (index y)⟩
  have hf (i : I) (x : X) : f (s i x) = ULift.up ((g x).down i) := by
    dsimp only [f]
    rw [hs, hi]
  have hl : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_exists_open _).2
    intro y
    obtain ⟨i, x, rfl⟩ := (h y).exists
    obtain ⟨U, hU, hx, hu⟩ := g.isLocallyConstant.exists_open x
    refine ⟨s i '' U, ho i U hU, ⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [hf, hf, show g z = g x from hu z hz]
  exact ⟨⟨f, hl⟩, fun i x => congrArg ULift.down (hf i x)⟩

variable [Ring Λ] [Finite I]

/-- 命題D.9 の局所自明化に用いる線形同値。有限個の番号は幾何ファイバーに由来し、
`hs` は切断の等式、`ho` と `h` は番号付けのグラフによる開分割から得る。
診断係数環は任意である。 -/
def readEquiv : LocallyConstant Y (ULift.{u+1} Λ) ≃ₗ[Λ]
    LocallyConstant X (ULift.{u+1} (I → Λ)) := by
  let read : LocallyConstant Y (ULift.{u+1} Λ) →ₗ[Λ]
      LocallyConstant X (ULift.{u+1} (I → Λ)) :=
    { toFun := fun f => (LocallyConstant.unflip fun i => f.comap (s i)).map
        (fun a => ULift.up (fun i => (a i).down))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearEquiv.ofBijective read ⟨?_, ?_⟩
  · intro f g he
    apply LocallyConstant.ext
    intro y
    obtain ⟨i, x, rfl⟩ := (h y).exists
    exact ULift.ext _ _ (congrArg (fun a => (a x).down i) he)
  · intro g
    obtain ⟨f, hf⟩ := exists_assembly Λ p s hs ho h g
    exact ⟨f, LocallyConstant.ext fun x => ULift.ext _ _ (funext fun i => hf i x)⟩

/-- 命題D.9 の遷移を計算する `readEquiv` の評価式。開分割上での第 `i` 成分は
対応する切断に沿った引き戻しである。 -/
theorem readEquiv_apply (f : LocallyConstant Y (ULift.{u+1} Λ)) (x : X) (i : I) :
    (readEquiv Λ p s hs ho h f x).down i = (f (s i x)).down := rfl

end SHIGURE.Diagnostic.Numbering
