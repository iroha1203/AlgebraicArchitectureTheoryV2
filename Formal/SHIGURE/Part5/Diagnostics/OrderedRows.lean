import Formal.SHIGURE.Part5.Diagnostics.OrderedSlot
import Formal.SHIGURE.Part5.Diagnostics.OrderedMovePair

/-!
# 構成16.2a　可変な記録の支持と全単射

## Implementation notes

各 Source の指定を依存関数で束ねる。記録の添字を保存するので同じ事実の反復を許す。
-/

open CategoryTheory SHIGURE.Transport SHIGURE.Transport.Exact SHIGURE.DeclarationContext
universe u w x y z
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

variable {I : Type u} {K : I → Type u} {X Y : Total K (native I)} (e : X ≅ Y)
  {S L : Type w} {J : S → Type y} (k : ∀ s, J s → Slot X)

/-- 構成16.2a の各記録を読むための宣言。依存閉包は所属判定で取る。 -/
def Slot.refs : (a : Slot X) → a.Value → Set (Declaration X.obj.lang.P)
  | .fact, f => {Declaration.ofFact f}
  | .args Γ, _ => Declaration.sorts Γ
  | .quantity q, _ => {.quantity q}
  | .law l, _ => {.law l}
  | .evidence p, _ => Declaration.formulaSupport p
  | .extra d, _ => {d}

/-- 構成16.2a の各記録の宣言参照は完全な名前替えの像となる。 -/
theorem Slot.refs_move (a : Slot X) (v : a.Value) :
    (a.move e).refs (a.reindex e v) = Exact.declarations (voc e) '' a.refs v := by
  cases a with
  | fact =>
    change {Declaration.ofFact (P := Y.obj.lang.P) (Rename.facts e v)} =
      Exact.declarations (voc e) '' {Declaration.ofFact v}
    rw [Rename.label, Set.image_singleton]
    rfl
  | args Γ => exact (move_sorts (voc e) Γ).symm
  | evidence p => exact (move_formulaSupport (voc e) p).symm
  | _ => simp only [Slot.move, Slot.refs, Set.image_singleton] <;> rfl

/-- 構成16.2a の一つの Source の記録。 -/
abbrev Entries (s : S) := ∀ j, (k s j).Value

/-- 構成16.2a の全ての指定を同時に移動する。 -/
def moveSlots (s : S) (j : J s) := (k s j).move e

/-- 構成16.2a の Source ごとの全単射。 -/
def rowEquiv (s : S) : Entries k s ≃ Entries (moveSlots e k) s :=
  Equiv.piCongrRight fun j => (k s j).reindex e

/-- 構成16.2a の宣言参照を一つの Source の全記録から集める。 -/
def rowRefs (rows : ∀ s, Entries k s) (s : S) := ⋃ j, (k s j).refs (rows s j)

/-- 構成16.2a の全記録から計算した参照を宣言の全単射に沿って運ぶ。 -/
theorem rowRefs_move (rows : ∀ s, Entries k s) (s : S) :
    rowRefs (moveSlots e k) (fun t => rowEquiv e k t (rows t)) s =
      Exact.declarations (voc e) '' rowRefs k rows s := by
  rw [rowRefs, rowRefs, Set.image_iUnion]
  exact congrArg Set.sUnion (congrArg Set.range (funext fun j =>
    Slot.refs_move e (k s j) (rows s j)))

end SHIGURE.Diagnostic.Refinement
