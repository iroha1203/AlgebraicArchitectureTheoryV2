import Formal.SHIGURE.Part5.Diagnostics.CellMap

/-!
# 命題16.2　セル対応の合成と退化面の整数条件

## Implementation notes

条件 2 の交代和を自由整数加群から線形に写す。これで後段の辺の像を取る操作と
診断係数環への係数変更を同じ議論で扱える。診断係数だけで零和を検査すると、
標数 2 では同じ辺の二つの正の出現も相殺してしまう。
合成で像を持つ辺と面は `Option.bind_eq_some_iff` で中間の出現を取り出すため、
退化したセルについて支持条件を課す必要がない。
-/

universe u

namespace SHIGURE.Diagnostic.CellMap

variable {X : Type*} {x y z : Option X}

/-- 命題16.2 条件 2 の整数零和を任意の加法可換群で評価する補題。
評価先には合成後または係数変更後の自由加群を使う。 -/
theorem map_cancel {A : Type*} [AddCommGroup A] (g : X → A)
    (h : atom ℤ x - atom ℤ y + atom ℤ z = 0) :
    (x.map g).getD 0 - (y.map g).getD 0 + (z.map g).getD 0 = 0 := by
  have eval (a : Option X) :
      Finsupp.linearCombination ℤ g (atom ℤ a) = (a.map g).getD 0 := by
    cases a <;> simp [Finsupp.linearCombination_single]
  simpa only [map_add, map_sub, map_zero, eval] using congrArg (Finsupp.linearCombination ℤ g) h

/-- 命題16.2 条件 2 の整数零和から、定義16.1 の診断係数環での零和を得る補題。 -/
theorem cancel_changeRing (Λ : Type*) [CommRing Λ]
    (h : atom ℤ x - atom ℤ y + atom ℤ z = 0) :
    atom Λ x - atom Λ y + atom Λ z = 0 := by
  have eval (a : Option X) :
      (a.map (fun i => Finsupp.single i (1 : Λ))).getD 0 = atom Λ a := by
    cases a <;> rfl
  simpa only [eval] using map_cancel (fun i => Finsupp.single i (1 : Λ)) h

/-- 命題16.2 の合成用の補題。前段が条件 2 の整数零和を満たせば、
後段の辺の像がどのように退化しても零和が保たれる。 -/
theorem cancel_bind {Y : Type*} (g : X → Option Y)
    (h : atom ℤ x - atom ℤ y + atom ℤ z = 0) :
    atom ℤ (x.bind g) - atom ℤ (y.bind g) + atom ℤ (z.bind g) = 0 := by
  have eval (a : Option X) :
      (a.map (fun i => atom ℤ (g i))).getD 0 = atom ℤ (a.bind g) := by
    cases a <;> rfl
  simpa only [eval] using map_cancel (fun i => atom ℤ (g i)) h

variable {K M N P : Cells.{u}}

/-- 命題16.2 の任意のセル対応で、前段の恒等対応を取り除く簡約規則。 -/
@[simp] theorem identity_thenMap (m : CellMap K M) : (identity K).thenMap m = m := rfl

/-- 命題16.2 の任意のセル対応で、後段の恒等対応を取り除く簡約規則。 -/
@[simp] theorem thenMap_identity (m : CellMap K M) : m.thenMap (identity M) = m := by
  ext <;> simp

/-- 命題16.2 の合成の結合則。セルの像の指定だけで成立する。 -/
theorem thenMap_assoc (m : CellMap K M) (n : CellMap M N) (p : CellMap N P) :
    (m.thenMap n).thenMap p = m.thenMap (n.thenMap p) := by
  ext <;> simp [Option.bind_assoc]

variable {m : CellMap K M} {n : CellMap M N}

/-- 命題16.2 の二つの比較が条件 1、2 を満たすとき、合成でも両条件が成立する。 -/
theorem Compatible.thenMap (hm : m.Compatible) (hn : n.Compatible) :
    (m.thenMap n).Compatible where
  edge e b h := by
    obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hs, ht⟩ := hm.edge e a ha
    simpa only [thenMap_v, Function.comp_apply, hs, ht] using hn.edge a b hb
  collapse e h := by
    cases ha : m.e e with
    | none => exact congrArg n.v (hm.collapse e ha)
    | some a =>
      obtain ⟨hs, ht⟩ := hm.edge e a ha
      rw [thenMap_e, ha, Option.bind_some] at h
      simpa only [thenMap_v, Function.comp_apply, hs, ht] using hn.collapse a h
  face f b h := by
    obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨h₀₁, h₀₂, h₁₂⟩ := hm.face f a ha
    simpa only [thenMap_e, h₀₁, h₀₂, h₁₂, Option.bind_some] using hn.face a b hb
  cancel f h := by
    cases ha : m.f f with
    | none => exact cancel_bind n.e (hm.cancel f ha)
    | some a =>
      obtain ⟨h₀₁, h₀₂, h₁₂⟩ := hm.face f a ha
      rw [thenMap_f, ha, Option.bind_some] at h
      simpa only [thenMap_e, h₀₁, h₀₂, h₁₂, Option.bind_some] using hn.cancel a h

/-- 命題16.2 の二段階の支持包含（条件 3）を、像のあるセルごとに合成する。 -/
theorem MapsSupport.thenMap {T U V : Type*} {ρ : T → U} {σ : U → V}
    {A : Support K T} {B : Support M U} {C : Support N V}
    (hm : m.MapsSupport ρ A B) (hn : n.MapsSupport σ B C) :
    (m.thenMap n).MapsSupport (σ ∘ ρ) A C where
  vertex v := (hn.vertex (m.v v)).comp (hm.vertex v)
  edge e b h := by
    obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.mp h
    exact (hn.edge a b hb).comp (hm.edge e a ha)
  face f b h := by
    obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.mp h
    exact (hn.face a b hb).comp (hm.face f a ha)

end SHIGURE.Diagnostic.CellMap
