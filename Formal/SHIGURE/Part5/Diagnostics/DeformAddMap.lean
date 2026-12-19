import Formal.SHIGURE.Part5.Diagnostics.DeformCellMap

/-!
# 定理16.22　三角形追加の収縮と命題16.2 のセル対応

## Implementation notes

追加頂点を指定辺の始点に戻し、新辺 c と新面を命題16.2 の退化セルとして扱う。
これらの像を既存のセル名で表すと、鎖写像の零成分を再現できない。
新辺 b は指定辺に送るため、退化面の交代和は整数係数で消える。
-/

universe u v

namespace SHIGURE.Diagnostic.Deformation.Addition

variable {K : Cells.{u}} (e : K.E) {T : Type v}

/-- 定理16.22 の三角形追加で指定した辺への収縮を命題16.2 のセル対応で表す。
辺の端点の一致を許す。 -/
def cellMap (e : K.E) : CellMap (cells (K := K) e) K where
  v
    | none => K.s e
    | some x => x
  e
    | none => none
    | some none => some e
    | some (some a) => some a
  f := id

/-- 定理16.22 の `cellMap` が追加した頂点・辺・面を送る先。 -/
theorem cellMap_new :
    (cellMap (K := K) e).v none = K.s e ∧
    (cellMap (K := K) e).e none = none ∧
    (cellMap (K := K) e).e (some none) = some e ∧
    (cellMap (K := K) e).f none = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- 定理16.22 の `cellMap` は指定辺を含む全ての旧セルを保つ。 -/
theorem cellMap_old :
    (∀ x : K.V, (cellMap (K := K) e).v (some x) = x) ∧
    (∀ a : K.E, (cellMap (K := K) e).e (some (some a)) = some a) ∧
    (∀ g : K.F, (cellMap (K := K) e).f (some g) = some g) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- 定理16.22 の収縮は命題16.2 の端点・三辺・退化条件を満たす。
追加面では c の退化と b の像が整数交代和を零にする。 -/
theorem compatible : (cellMap (K := K) e).Compatible where
  edge a b h := by
    rcases a with _ | (_ | a) <;> cases h <;> exact ⟨rfl, rfl⟩
  collapse a h := by
    rcases a with _ | (_ | a) <;> cases h
    rfl
  face f g h := by
    cases f <;> cases h
    exact ⟨rfl, rfl, rfl⟩
  cancel f h := by
    cases f <;> cases h
    exact sub_add_cancel (0 : K.E →₀ ℤ) (Finsupp.single e 1)

/-- 定理16.22 の追加セルの支持等式から命題16.2 の支持条件が従う。
各像の支持は元の支持と等しいので、任意の支持に対して成立する。 -/
theorem maps (U : Support K T) : (cellMap e).MapsSupport id (support e U) U where
  vertex x := by
    cases x <;> exact fun _ hx => hx
  edge a b h := by
    rcases a with _ | (_ | a) <;> cases h <;> exact fun _ ha => ha
  face f g h := by
    cases f <;> cases h
    exact fun _ hf => hf

/-- 定理16.22 の任意の可換係数環で、三角形追加の収縮は命題16.2 の
`cellMap` から得られる鎖写像そのものである。 -/
theorem r_eq (Λ : Type*) [CommRing Λ] :
    r (K := K) e Λ = fromMap (cellMap e) (compatible e) Λ := by
  apply fromMap_ext
  · intro x
    rw [r_v]
    cases x <;> rfl
  · intro a
    rw [r_e]
    rcases a with _ | (_ | a) <;> rfl
  · intro f
    rw [r_f]
    cases f <;> rfl

end SHIGURE.Diagnostic.Deformation.Addition
