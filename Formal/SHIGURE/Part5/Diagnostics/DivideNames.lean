import Formal.SHIGURE.Part5.Diagnostics.DivideOccurrence
import Mathlib.Logic.Equiv.Option

/-!
# 定理16.22　辺の再分割での名前の復元

## Implementation notes

追加辺と追加面には、同じ出現全単射の逆で読んだ添字を使う。個数の一致だけでは
各位置での接続が決まらないため、単射の像とその補集合を直和に分けて名前を戻す。
辺ではさらに二つの Option に対応して b と c を順に戻す。
-/

universe u v w
noncomputable section
namespace SHIGURE.Diagnostic.Deformation.Division.Pattern
open scoped Classical
variable {L : Cells.{u}} {T : Type v} {W : Support L T} {O : Type w} (p : Pattern W O)

/-- 定理16.22 の追加名を戻す補助同型。単射性は逆パターンの名前の相異から得る。 -/
private def restore {A : Type u} (f : O → A) (hf : Function.Injective f) :
    {a : A // a ∉ Set.range f} ⊕ O ≃ A :=
  ((Equiv.sumComm _ _).trans (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _))).trans
    (Equiv.sumCompl (· ∈ Set.range f))

/-- 定理16.22 の相異条件により、出現辺は c と b を除いた集合に属する。 -/
private def extra (o : O) : {a : {x // x ≠ p.c} // a ≠ ⟨p.b,p.cb.symm⟩} :=
  ⟨⟨p.d o,p.dc o⟩,fun h => p.db o (congrArg Subtype.val h)⟩

/-- 定理16.22 の逆パターンでの追加辺の相異は c と b を除いても保たれる。 -/
private theorem extra_injective : Function.Injective p.extra := by
  intro o q h
  exact p.inj_d (congrArg (fun a => a.val.val) h)

/-- 定理16.22 の復元辺以外の旧辺を、指定された全ての追加辺の補集合と同定する。 -/
private def keptNames :
    {a : Option p.Kept // a ≠ none} ≃ {a // a ∉ Set.range p.extra} where
  toFun
    | ⟨none,h⟩ => (h rfl).elim
    | ⟨some a,_⟩ =>
      ⟨⟨⟨a.val,a.property.1⟩,fun h => a.property.2.1 (congrArg Subtype.val h)⟩,by
        rintro ⟨o,h⟩
        exact a.property.2.2 ⟨o,congrArg (fun x => x.val.val) h⟩⟩
  invFun a :=
    ⟨some ⟨a.val.val.val,a.val.val.property,fun h => a.val.property (Subtype.ext h),by
      rintro ⟨o,h⟩
      exact a.property ⟨o,Subtype.ext (Subtype.ext h)⟩⟩,Option.some_ne_none _⟩
  left_inv
    | ⟨none,h⟩ => (h rfl).elim
    | ⟨some _,_⟩ => rfl
  right_inv _ := rfl

/-- 定理16.22 の再分割での辺名の全単射。逆パターンの相異条件と復元した出現全単射を使う。 -/
def edgeNames : (cells (K := p.old) none).E ≃ L.E :=
  let links := (Equiv.sumCongr p.keptNames p.occurrences.symm).trans
    (restore p.extra p.extra_injective)
  let withB := (Equiv.optionCongr links).trans
    (Equiv.optionSubtypeNe (⟨p.b,p.cb.symm⟩ : {x // x ≠ p.c}))
  (Equiv.optionCongr withB).trans (Equiv.optionSubtypeNe p.c)

/-- 定理16.22 の edgeNames は逆パターンの始点側の辺名を戻す。 -/
theorem edgeNames_c : p.edgeNames none = p.c := rfl

/-- 定理16.22 の edgeNames は逆パターンの終点側の辺名を戻す。 -/
theorem edgeNames_b : p.edgeNames (some none) = p.b := rfl

/-- 定理16.22 の edgeNames は復元した出現の添字で指定された辺名を戻す。 -/
theorem edgeNames_d (o : Occ (K := p.old) none) :
    p.edgeNames (some (some (.inr o))) = p.d (p.occurrences.symm o) := rfl

/-- 定理16.22 の edgeNames は削除を免れた辺の名前を保つ。 -/
theorem edgeNames_kept (a : p.Kept) :
    p.edgeNames (some (some (.inl ⟨some a,Option.some_ne_none _⟩))) = a.val := rfl

/-- 定理16.22 の再分割での面名の全単射。逆パターンの追加面の相異と出現全単射を使う。 -/
def faceNames : (cells (K := p.old) none).F ≃ L.F :=
  (Equiv.sumCongr (Equiv.refl p.Central) p.occurrences.symm).trans (restore p.t p.inj_t)

/-- 定理16.22 の faceNames は逆パターンで残した中心面の名前を保つ。 -/
theorem faceNames_central (g : p.Central) : p.faceNames (.inl g) = g.val := rfl

/-- 定理16.22 の faceNames は出現辺と同じ添字で逆パターンの追加面の名前を戻す。 -/
theorem faceNames_t (o : Occ (K := p.old) none) :
    p.faceNames (.inr o) = p.t (p.occurrences.symm o) := rfl

end SHIGURE.Diagnostic.Deformation.Division.Pattern
