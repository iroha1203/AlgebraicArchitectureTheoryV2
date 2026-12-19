import Formal.SHIGURE.Part5.Diagnostics.CellDual

/-!
# 命題16.2　退化を許すセル対応

## Implementation notes

辺と面の退化を Option.none で表し、像がある場合は出現をそのまま保存する。退化面の条件は整数係数の自由加群で検査する。
-/

universe u v w
noncomputable section
namespace SHIGURE.Diagnostic

variable {K M N : Cells.{u}} {T : Type v} {U : Type w}

/-- 命題16.2 の原始比較で指定するセルの像。 -/
@[ext] structure CellMap (K M : Cells.{u}) where
  /-- 頂点の像。 -/
  v : K.V → M.V
  /-- 辺の像。退化した場合は none。 -/
  e : K.E → Option M.E
  /-- 面の像。退化した場合は none。 -/
  f : K.F → Option M.F

namespace CellMap

/-- 命題16.2 の零を許す基底元。退化したセルは零に送る。 -/
def atom (Λ : Type*) [CommRing Λ] {X : Type*} : Option X → (X →₀ Λ)
  | none => 0
  | some x => Finsupp.single x 1

/-- 命題16.2 の退化の規約。atom Λ none を 0 に簡約する。 -/
@[simp] theorem atom_none (Λ : Type*) [CommRing Λ] {X : Type*} :
    atom Λ (none : Option X) = 0 := rfl

/-- 命題16.2 の退化しない場合の規約。atom Λ (some x) を Finsupp.single x 1 に簡約する。 -/
@[simp] theorem atom_some (Λ : Type*) [CommRing Λ] {X : Type*} (x : X) :
    atom Λ (some x) = Finsupp.single x 1 := rfl

/-- 命題16.2 の辺と面に関する条件。 -/
structure Compatible (m : CellMap K M) : Prop where
  /-- 辺の像の両端を保つ。 -/
  edge : ∀ e b, m.e e = some b → m.v (K.s e) = M.s b ∧ m.v (K.t e) = M.t b
  /-- 退化辺では両端の像が一致する。 -/
  collapse : ∀ e, m.e e = none → m.v (K.s e) = m.v (K.t e)
  /-- 面の像の三辺を保つ。 -/
  face : ∀ f b, m.f f = some b → m.e (K.e01 f) = some (M.e01 b) ∧
    m.e (K.e02 f) = some (M.e02 b) ∧ m.e (K.e12 f) = some (M.e12 b)
  /-- 退化面では三辺の像の整数交代和が零になる。 -/
  cancel : ∀ f, m.f f = none →
    atom ℤ (m.e (K.e01 f)) - atom ℤ (m.e (K.e02 f)) + atom ℤ (m.e (K.e12 f)) = 0

/-- 命題16.2 の支持条件。退化セルの支持には条件を置かない。 -/
structure MapsSupport (m : CellMap K M) (ρ : T → U) (A : Support K T)
    (B : Support M U) : Prop where
  /-- 全頂点の支持を保つ。 -/
  vertex : ∀ v, Set.MapsTo ρ (A.v v) (B.v (m.v v))
  /-- 像を持つ辺の支持を保つ。 -/
  edge : ∀ e b, m.e e = some b → Set.MapsTo ρ (A.e e) (B.e b)
  /-- 像を持つ面の支持を保つ。 -/
  face : ∀ f b, m.f f = some b → Set.MapsTo ρ (A.f f) (B.f b)

/-- 命題16.2 の恒等対応。 -/
@[simps] def identity (K : Cells.{u}) : CellMap K K := ⟨id, some, some⟩

/-- 命題16.2 の合成。どちらかで退化した像は退化する。 -/
@[simps] def thenMap (m : CellMap K M) (n : CellMap M N) : CellMap K N :=
  ⟨n.v ∘ m.v, fun e => (m.e e).bind n.e, fun f => (m.f f).bind n.f⟩


/-- 命題16.2 の恒等対応はすべての出現を保つ。 -/
theorem compatible_identity (K : Cells) : (identity K).Compatible where
  edge e b h := by cases h; exact ⟨rfl, rfl⟩
  collapse e h := by cases h
  face f b h := by cases h; exact ⟨rfl, rfl, rfl⟩
  cancel f h := by cases h

/-- 命題16.2 の恒等対応は指定された任意の支持を保つ。 -/
theorem maps_identity {K : Cells} {T : Type*} (A : Support K T) :
    (identity K).MapsSupport id A A where
  vertex _ _ h := h
  edge _ _ h := by cases h; exact fun _ h => h
  face _ _ h := by cases h; exact fun _ h => h

end CellMap

end SHIGURE.Diagnostic
