import Formal.SHIGURE.Part5.Transport.ContextTyped

/-!
# 設定14.9(4)　型とパラメータの単位と二段の合成

## Implementation notes

厳密表示では規則の原始写像を合成し、各段で適用域を確かめる。
出力だけでなく中間型とパラメータでも可換式は合成で保たれる。
-/

open CategoryTheory SHIGURE.ConstrainedChanges
universe u v w z
noncomputable section
namespace SHIGURE.Transport.Solution

variable {S : RuleShape.{u}} {A B C D : RuleData.{u,v} S}
    {f : RuleMap A B} {g : RuleMap B D} {k : RuleMap A C} {l : RuleMap C D}

namespace Typed

/-- 記号をすべて保つ恒等の型写像。 -/
def identity (R : RuleData.{u,v} S) : RuleMap R R where
  onData _ := id
  onParameter _ := id
  domain_mem _ x := x.property
  interpret_comm _ _ := rfl

/-- 適用域を順に保存する型写像の合成。 -/
def chain (f : RuleMap A B) (g : RuleMap B D) : RuleMap A D where
  onData i := g.onData i ∘ f.onData i
  onParameter r := g.onParameter r ∘ f.onParameter r
  domain_mem r x := g.domain_mem r ⟨_,f.domain_mem r x⟩
  interpret_comm r x :=
    (congrArg (g.onData _) (f.interpret_comm r x)).trans (g.interpret_comm r _)

/-- 恒等の制限と各型の写像の可換性。 -/
theorem unit (f : RuleMap A B) : Typed (identity A) f f (identity B) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

/-- 二つの制限または係数変更の正方形を縦に合成する。 -/
theorem paste {A' B' : RuleData.{u,v} S}
    {a : RuleMap B A'} {b : RuleMap A' B'} {c : RuleMap D B'}
    (first : Typed f g k l) (second : Typed a b g c) :
    Typed (chain f a) b k (chain l c) where
  data i x := (second.data i _).trans (congrArg (c.onData i) (first.data i x))
  parameter r p :=
    (second.parameter r _).trans (congrArg (c.onParameter r) (first.parameter r p))

/-- 型写像を合成してから証人を運ぶ式。 -/
theorem chain_witness (f : RuleMap A B) (g : RuleMap B D)
    (W : Witness S) (x : W.Value A) : W.map (chain f g) x = W.map g (W.map f x) := by
  induction W with
  | empty => rfl
  | atom i => rfl
  | pair a b ha hb =>
    obtain ⟨x,y⟩ := x
    rw [Witness.map_pair,Witness.map_pair,Witness.map_pair,ha,hb]

end Typed
end SHIGURE.Transport.Solution
