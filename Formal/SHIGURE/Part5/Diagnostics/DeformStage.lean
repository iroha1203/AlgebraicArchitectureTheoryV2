import Formal.SHIGURE.Part5.Diagnostics.DeformBasic
import Formal.SHIGURE.Part5.Diagnostics.DeformPreimage
import Formal.SHIGURE.Part5.Diagnostics.CellComparisonSupport

/-!
# 定理16.22　十分な reading と支持を持つ各段階

## Implementation notes

支持集合 A と十分な reading を一緒に動かす。全体の可視系と各 Law 値での可視系を Option で同時に扱い、ラベル集合が空でも全体の結果を取り出せるようにする。
-/

universe u v w r s t
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {S I : Type s} {V : I → Type t} {D : ReadingData S I V}
  {K L : Cells.{u}} {T : Type v}

/-- 定理16.22 の有限列の各段階。十分性と face 単調性は定義16.1 の入力に含まれる。 -/
structure Stage (D : ReadingData S I V) where
  /-- 現在のセル系。 -/
  K : Cells.{u}
  /-- 現在の reading の値域。 -/
  T : Type v
  /-- 指定された Law を評価する入力。 -/
  P : Input D K T
  /-- 比較する支持領域。 -/
  A : Set T

namespace Stage
variable (p : Stage.{u,v,s,t} D)

/-- 定理16.22 で全支持領域または Law の指定値を選ぶ部分集合。 -/
def region : Option (Label D.value) → Set p.T
  | none => p.A
  | some a => labelSet D.value p.P.q p.P.surj a ∩ p.A

/-- 定理16.22 で選んだ部分集合の可視セル系。 -/
def selected (a : Option (Label D.value)) := p.P.support.visible p.P.mono (p.region a)

/-- 定理16.22 でラベルを指定しないときは任意の支持部分系を得る。 -/
theorem selected_none : p.selected none = p.P.support.visible p.P.mono p.A := rfl

/-- 定理16.22 の各 Law 成分は命題16.2 の制限を取った定義16.1 の実際の入力と一致する。 -/
theorem selected_some (a : Label D.value) :
    p.selected (some a) = (p.P.restrict p.A).visible a :=
  (p.P.visible_restrict p.A a).symm

/-- 定理16.22 の一歩で reading を固定してセル系を変える。単調性は操作から得る。 -/
def move {L : Cells.{u}} {W : Support L p.T} (d : Basic.{u,v,w} p.P.support W) :
    Stage.{u,v,s,t} D where
  K := L
  T := p.T
  P := { sources := p.P.sources, labels := p.P.labels, q := p.P.q, surj := p.P.surj
         sufficient := p.P.sufficient, support := W, mono := d.mono p.P.mono }
  A := p.A

/-- 定理16.22 の基本変形は選ぶ reading 値の集合を変えない。 -/
theorem selected_move {L : Cells.{u}} {W : Support L p.T} (d : Basic.{u,v,w} p.P.support W)
    (a : Option (Label D.value)) :
    (p.move d).selected a = W.visible (d.mono p.P.mono) (p.region a) := by
  cases a <;> rfl

/-- 定理16.22 の十分な細分。細側の十分性は粗側と分解式から従う。 -/
def finer {F : Type v} (q : S → F) (h : Function.Surjective q) (ρ : F → p.T)
    (e : p.P.q = ρ ∘ q) : Stage.{u,v,s,t} D where
  K := p.K
  T := F
  P := { sources := p.P.sources, labels := p.P.labels, q := q, surj := h
         sufficient := p.P.sufficient.of_coarsen e, support := inverseSupport p.P.support ρ
         mono := inverse_mono p.P.mono ρ }
  A := ρ ⁻¹' p.A

/-- 定理16.22 の細分では Law 値と支持領域の両方を同時に逆像にする。 -/
theorem selected_finer {F : Type v} (q : S → F) (h : Function.Surjective q) (ρ : F → p.T)
    (e : p.P.q = ρ ∘ q) (a : Option (Label D.value)) :
    (p.finer q h ρ e).selected a =
      (inverseSupport p.P.support ρ).visible (inverse_mono p.P.mono ρ) (ρ ⁻¹' p.region a) := by
  cases a with
  | none => rfl
  | some a =>
    exact congrArg ((inverseSupport p.P.support ρ).visible (inverse_mono p.P.mono ρ))
      (preimage_labelSet_inter D.value h p.P.surj p.P.sufficient e a p.A).symm

/-- 定理16.22 の基本変形では同じ reading に新しい支持を載せる。 -/
theorem move_data {L : Cells.{u}} {W : Support L p.T} (d : Basic.{u,v,w} p.P.support W) :
    (p.move d).P.q = p.P.q ∧ (p.move d).P.support = W ∧ (p.move d).A = p.A :=
  ⟨rfl,rfl,rfl⟩

/-- 定理16.22 の十分な細分ではセルの支持と領域を同じ写像で引き戻す。 -/
theorem finer_data {F : Type v} (q : S → F) (h : Function.Surjective q) (ρ : F → p.T)
    (e : p.P.q = ρ ∘ q) :
    (p.finer q h ρ e).P.q = q ∧
    (p.finer q h ρ e).P.support = inverseSupport p.P.support ρ ∧
    (p.finer q h ρ e).A = ρ ⁻¹' p.A :=
  ⟨rfl,rfl,rfl⟩

end Stage

end SHIGURE.Diagnostic.Deformation
