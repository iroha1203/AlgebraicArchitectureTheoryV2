import Formal.SHIGURE.Part5.Diagnostics.OrderedRows

/-!
# 構成16.2a　任意の指定評価と観測の同時移送

## Implementation notes

式の型と値の型は共通の表示を使う。構成14.4 の完全対応から得た各行の全単射に沿って評価を移す。量と Law の具体的な読み方は各座標で照合できる。
-/

open CategoryTheory SHIGURE.Transport SHIGURE.Transport.Exact SHIGURE.DeclarationContext
universe u w x y z
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

variable {I : Type u} {K : I → Type u} {X Y : Total K (native I)} (e : X ≅ Y)
  {S L : Type w} {J : S → Type y} (k : ∀ s, J s → Slot X)
  (rows : ∀ s, Entries k s) {W : L → Type x} {E : L → Type z}
  (expr : ∀ l, E l) (val : ∀ l, E l → ∀ s, Entries k s → W l)
  {B : Type*} (obs : ∀ s, Entries k s → B)

/-- 構成16.2a の全記録の同時移送。反復を区別する位置も組に残す。 -/
def sourceEquiv : (Σ s, Entries k s) ≃ Σ s, Entries (moveSlots e k) s :=
  Equiv.sigmaCongrRight (rowEquiv e k)

/-- 構成16.2a で指定した Source の移動先を計算する。 -/
theorem sourceEquiv_apply (s : S) :
    sourceEquiv e k ⟨s, rows s⟩ = ⟨s, rowEquiv e k s (rows s)⟩ := rfl

/-- 構成16.2a の指定した有限族の記録を移す。有限性は比較でだけ使う。 -/
def moveRows (s : S) := rowEquiv e k s (rows s)

/-- 構成16.2a の原始観測を行ごとの完全対応で運ぶ。 -/
def moveRead (s : S) (v : Entries (moveSlots e k) s) : B :=
  obs s ((rowEquiv e k s).symm v)

/-- 構成16.2a の移動後の原始観測は元の行での読み出しを再現する。 -/
theorem moveRead_eq :
    (fun s => moveRead e k obs s (moveRows e k rows s)) = fun s => obs s (rows s) :=
  funext fun s => congrArg (obs s) ((rowEquiv e k s).symm_apply_apply (rows s))

/-- 構成16.2a で有限個の指定式を任意の型の記録から評価する。 -/
def rowData : ReadingData S L W where
  Expr := E
  expr := expr
  eval l a s := val l a s (rows s)

/-- 構成16.2a の評価は選択した式以外も同じ全単射に沿って運べる。 -/
theorem moveData_eq :
    rowData (moveSlots e k) (moveRows e k rows) expr
      (fun l a => moveRead e k (val l a)) = rowData k rows expr val := by
  unfold rowData
  congr 1
  exact funext fun l => funext fun a => moveRead_eq e k rows (val l a)

end SHIGURE.Diagnostic.Refinement
