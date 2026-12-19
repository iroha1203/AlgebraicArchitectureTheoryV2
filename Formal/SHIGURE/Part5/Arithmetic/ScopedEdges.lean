import Formal.SHIGURE.Part5.Arithmetic.ScopedRemove

/-!
# 構成16.28　許可された辺補正の整数基底

## Implementation notes

式 (11.4) で補正を零にする固定辺と禁止候補を一つの集合にまとめ、制限の核に
`remainingBasis` を適用する。許可候補だけを添字にすると常に許可される辺が落ちるため、
除去集合の補集合を使う。元の辺名を保つので、平行辺にも別々の座標が残る。
-/

open CategoryTheory Module
universe u v w t i j m n s r
noncomputable section
namespace SHIGURE.Ariadne.Integral
open Piece

variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V}
  (L : Layout K) (R : Selection p q X) (S : Set L.Candidate)

/-- 構成16.28 の一次で除く辺。第11章の固定部分と許可範囲から定める。 -/
def excluded : Set (Edge V) := L.P.edges ∪ Subtype.val '' Sᶜ

/-- 構成16.28 の `excluded` の判定。式 (11.4) の二つの零条件に対応する。 -/
theorem mem_excluded (e : Edge V) :
    e ∈ excluded L S ↔ e ∈ L.P.edges ∨ ∃ c : L.Candidate, c ∉ S ∧ c.val = e := Iff.rfl

/-- 構成16.28 の一次を制限の核と同定する。式 (11.4) の条件だけを使い、
セルの有限性や核の自由性は基底の構成まで必要としない。 -/
theorem C1_eq_ker_cut :
    L.C1 R S = (cut (fun e : Edge V => R.A e.2.1) (excluded L S)).ker := by
  apply AddSubgroup.ext
  intro h
  rw [Layout.mem_C1, AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
  constructor
  · rintro ⟨hP, hS⟩
    funext ⟨e, he⟩
    rcases (mem_excluded L S e).mp he with hf | ⟨c, hc, rfl⟩
    · exact congrFun hP ⟨e, hf⟩
    · exact hS c hc
  · intro hz
    refine ⟨funext fun e => congrFun hz ⟨e.val, Or.inl e.property⟩, ?_⟩
    exact fun c hc => congrFun hz ⟨c.val, Or.inr ⟨c, hc, rfl⟩⟩

variable [Finite (Edge V)] (r : V → ℕ) (b : ∀ x, Basis (Fin (r x)) ℤ (R.A x))

/-- 構成16.28 の一次の整数基底。有限セル表示の辺の有限性と各頂点の指定整数基底を使う。 -/
def edgeBasis :
    Basis (Σ e : ↥(excluded L S)ᶜ, Fin (r e.val.2.1)) ℤ (L.C1 R S) :=
  (remainingBasis (fun e : Edge V => R.A e.2.1) (excluded L S)
    (fun e => r e.2.1) (fun e => b e.2.1)).map
    (AddEquiv.addSubgroupCongr (C1_eq_ker_cut L R S).symm).toIntLinearEquiv

/-- 構成16.28 の `edgeBasis` の座標公式。残した辺の終点の指定基底で補正を読み取る。 -/
theorem edgeBasis_repr (h : L.C1 R S) (e : ↥(excluded L S)ᶜ) (k : Fin (r e.val.2.1)) :
    (edgeBasis L R S r b).repr h ⟨e, k⟩ = (b e.val.2.1).repr (h.val e.val) k := rfl

end SHIGURE.Ariadne.Integral
