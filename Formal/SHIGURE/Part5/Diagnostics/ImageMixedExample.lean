import Formal.SHIGURE.Part5.Diagnostics.ImageMaps
import Formal.SHIGURE.Part5.Diagnostics.OrderedCompatible

/-!
# 構成16.5　混在面の二つの型

## Implementation notes

構成16.2a の昇順三添字を同じ二添字へ送る二つの細分で、退化する辺を入れ替える。
粗辺の一致だけでは Γ の成分の一致を検査できないので、成分への写像と
定数 1 に対する ε の値を両方調べる。これで退化辺の値 0 と区別できる。
-/

namespace SHIGURE.Diagnostic.Image.MixedExample

/-- 構成16.2a の添字写像の例。最初に true へ送る添字を t とする。 -/
def cut (t i : Fin 3) : Bool := decide (t ≤ i)

/-- 構成16.2a の弱単調性を添字の順序の推移律で確認する `cut` の補題。 -/
theorem monotone_cut (t : Fin 3) : Monotone (cut t) := by
  intro i j hij
  exact Bool.le_iff_imp.mpr fun h => decide_eq_true ((of_decide_eq_true h).trans hij)

/-- 構成16.5 の細面に使う構成16.2a の昇順三添字。 -/
def triangle : Ordered.Face (Fin 3) := ⟨(0, 1, 2), by decide⟩

local notation "e₀₁" => Cells.e01 (Ordered.cells (Fin 3)) triangle
local notation "e₀₂" => Cells.e02 (Ordered.cells (Fin 3)) triangle
local notation "e₁₂" => Cells.e12 (Ordered.cells (Fin 3)) triangle

/-- 構成16.5 の Γ を取る粗辺。両細分で同じ昇順二添字を使う。 -/
def bridge : Ordered.Edge Bool := ⟨(false, true), by decide⟩

/-- 構成16.5(3) の ε の計算補題。混在面の二辺の成分の一致と残る辺の退化を
入力とし、`eps_one` を具体例の定数 1 に適用する。 -/
private theorem values {K M : Cells} {m : CellMap K M} {hm : m.Compatible}
    {a b c : K.E} {g : Links m hm} (ha : sendEdge m hm a = some g)
    (hb : sendEdge m hm b = some g) (hc : sendEdge m hm c = none) :
    let y := (eps m hm).f 1 (fun _ => (1 : ℚ))
    y a = 1 ∧ y b = 1 ∧ y c = 0 := by
  dsimp only
  rw [eps_one, eps_one, eps_one, ha, hb, hc]
  exact ⟨rfl, rfl, rfl⟩

/-- 構成16.5(1)(3) の (⊥,e,e) の例。構成16.2a の整合性は `monotone_cut`
から得る。e02 と e12 の持ち上げは同じ成分を定め、e01 だけが退化する。 -/
theorem collapse_01 :
    let m := Ordered.map (cut 2)
    let hm := Ordered.map_compatible (monotone_cut 2)
    let s := sendEdge m hm
    let y := (eps m hm).f 1 (fun _ => (1 : ℚ))
    m.f triangle = none ∧
      (∃ g : Component (gamma m hm bridge),
        s e₀₂ = some ⟨bridge, g⟩ ∧ s e₁₂ = some ⟨bridge, g⟩) ∧
      s e₀₁ = none ∧
      y e₀₂ = 1 ∧ y e₁₂ = 1 ∧ y e₀₁ = 0 := by
  let m := Ordered.map (cut 2)
  let hm := Ordered.map_compatible (monotone_cut 2)
  let f : OverMixed m bridge := ⟨triangle, rfl, rfl⟩
  have eq := sendEdge_mixed m hm f
  rw [other_left m hm f rfl] at eq
  have h02 := sendEdge_some m hm e₀₂ bridge rfl
  have h12 := eq.symm.trans h02
  have h01 := sendEdge_none m hm e₀₁ rfl
  exact ⟨rfl, ⟨_, h02, h12⟩, h01, values h02 h12 h01⟩

/-- 構成16.5(1)(3) の (e,e,⊥) の例。構成16.2a の整合性は `monotone_cut`
から得る。e02 と e01 の持ち上げは同じ成分を定め、e12 だけが退化する。 -/
theorem collapse_12 :
    let m := Ordered.map (cut 1)
    let hm := Ordered.map_compatible (monotone_cut 1)
    let s := sendEdge m hm
    let y := (eps m hm).f 1 (fun _ => (1 : ℚ))
    m.f triangle = none ∧
      (∃ g : Component (gamma m hm bridge),
        s e₀₂ = some ⟨bridge, g⟩ ∧ s e₀₁ = some ⟨bridge, g⟩) ∧
      s e₁₂ = none ∧
      y e₀₂ = 1 ∧ y e₀₁ = 1 ∧ y e₁₂ = 0 := by
  let m := Ordered.map (cut 1)
  let hm := Ordered.map_compatible (monotone_cut 1)
  let f : OverMixed m bridge := ⟨triangle, rfl, rfl⟩
  have eq := sendEdge_mixed m hm f
  rw [other_right m hm f rfl] at eq
  have h02 := sendEdge_some m hm e₀₂ bridge rfl
  have h01 := eq.symm.trans h02
  have h12 := sendEdge_none m hm e₁₂ rfl
  exact ⟨rfl, ⟨_, h02, h01⟩, h12, values h02 h01 h12⟩

end SHIGURE.Diagnostic.Image.MixedExample
