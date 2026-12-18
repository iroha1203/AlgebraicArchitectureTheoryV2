import Formal.SHIGURE.Part5.Transport.ExactNative
import Formal.SHIGURE.Part5.Transport.ExactBaseExample

/-!
# 構成14.4　値反転の下の原始名の再添字づけ

## Implementation notes

二つの状態をそのまま二値で観測する。値を読む名前の対応と、観測の外部値を
変更する写像は異なる段階で作用する。ここで元の観測を保持することを確かめる。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.Exact.Sample

/-- 状態と二つの値 sort の担体。 -/
def states : Option Bool → Type
  | none => Bool
  | some s => carrier s

/-- 状態を恒等写像で観測する実現。 -/
def observed : Structure symbols where
  carrier := states
  total _ x := x .here
  relation r := nomatch r
  partialDomain p := nomatch p
  partialValue p := nomatch p
  quantity _ x := (show Bool from x (s := (none : Option Bool)) .here)

/-- 反射律を満たす実現を原始名の圏に入れる。 -/
def sample : Native Unit where
  lang := base.lang
  model := ⟨observed, by intro i x _; rfl⟩

/-- 同じ底の反転から実現を再添字づけるための同型。 -/
def nameIso : sample.lang ≅ base.lang := (Base.vocabulary _).mapIso flip

/-- 再添字づけの後も値 sort に記録された観測値は変わらない。 -/
theorem raw_observation (xs : Assignment states [none]) :
    (Native.reindex nameIso).model.obj.quantity () xs = observed.quantity () xs := by
  change ((SignatureNames.identity symbols).restrict observed).quantity () xs = _
  rw [SignatureNames.restrict_quantity_apply]
  rfl

end SHIGURE.Transport.Exact.Sample
