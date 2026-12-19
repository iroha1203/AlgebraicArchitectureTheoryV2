import Formal.SHIGURE.Part5.Transport.ContextValues
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# 設定14.9(4)　出力に影響しない入力の比較

## Implementation notes

二つの文脈の間に射があり、最終演算はビットを捨てる。
最終値だけが可換でも、指定された入力写像の非可換性は検出される。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.Solution.Formula.Example

/-- 二つの文脈で同じ値を読む。 -/
def bits : Codiscrete Bool ⥤ Type := (Functor.const _).obj Bool

/-- 最終出力は単元。 -/
def units : Codiscrete Bool ⥤ Type := (Functor.const _).obj Unit

/-- ビットを読み取った後に単元を返す。 -/
def discard : Formula (Discrete Bool) Unit :=
  .node (A := fun _ : Fin 1 => Bool) (fun _ => ()) (fun _ => .leaf (𝟭 _))

/-- 読み取り後の値写像を記録した木。 -/
def chosen (j : Codiscrete Bool → Bool → Bool) : Values (Codiscrete Bool) :=
  .node units units (fun _ => id) (n := 1)
    (fun _ => .node bits bits j (n := 0) Fin.elim0)

/-- 一方の文脈でのみ反転。 -/
def toggle (a : Codiscrete Bool) : Bool → Bool := if a.as then Bool.not else id

/-- 真偽の文脈間の射で可換性が破れる。 -/
theorem fails : ¬ Natural (E := bits) (E' := bits) toggle :=
  fun h => Bool.false_ne_true (h (a := ⟨false⟩) (b := ⟨true⟩) () false)

/-- 最終出力が恒等であっても入力の破れが検出される。 -/
theorem incoherent : ¬ (chosen toggle).Coherent := fun h => fails (h.2 0).1

/-- 値をそのまま保つ場合は全ての段が可換する。 -/
theorem works : Aligned (B := Codiscrete Bool) (X := fun _ => Discrete Bool)
    (Y := fun _ => Discrete Bool) (E := units) (E' := units)
    (fun _ => 𝟭 _) (fun _ => 𝟭 _) (fun _ => 𝟭 _)
    (fun _ => discard) (fun _ => discard) (fun _ => id) (chosen (fun _ => id)) :=
  .node (X := fun _ => Discrete Bool) (Y := fun _ => Discrete Bool)
    (F := fun _ => 𝟭 _) (E := units) (E' := units) (j := fun _ => id)
    (A := fun _ : Fin 1 => bits) (A' := fun _ => bits)
    (op := fun _ _ => ()) (op' := fun _ _ => ())
    (r := fun _ _ => .leaf (𝟭 _)) (s := fun _ _ => .leaf (𝟭 _))
    (fun _ _ => rfl) (fun _ _ => id)
    (trees := fun _ => .node bits bits (fun _ => id) (n := 0) Fin.elim0)
    (fun _ => .leaf (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- 入力の非可換性を隠すことはできない。 -/
theorem rejects : ¬ Aligned (B := Codiscrete Bool) (X := fun _ => Discrete Bool)
    (Y := fun _ => Discrete Bool) (E := units) (E' := units)
    (fun _ => 𝟭 _) (fun _ => 𝟭 _) (fun a => Discrete.functor (fun b => Discrete.mk (toggle a b)))
    (fun _ => discard) (fun _ => discard) (fun _ => id) (chosen toggle) :=
  fun h => incoherent h.coherent

end SHIGURE.Transport.Solution.Formula.Example
