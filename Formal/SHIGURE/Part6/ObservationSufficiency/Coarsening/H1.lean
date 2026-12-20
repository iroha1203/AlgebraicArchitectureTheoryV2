import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Visible
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Cochain
import Mathlib.Data.Fintype.Sets

/-!
# 構成20.8　有理一次コホモロジーと安全性

## Implementation notes

構成20.8 では面が空なので、一次コチェインのすべてが閉じている。
零次微分の余核を用いると、閉元への型変換を挟まずに代表で比較できる。
安全性には実際の誘導写像の全単射性を課す。二つの空間の次元の一致だけでは
その写像の核と余核が消えるとは限らない。
-/

namespace SHIGURE.Coarsening.Table

open Diagnostic

universe u
variable (M : Table.{u})

/-- 構成20.8 の可視グラフの一次コチェインはすべて閉じている。 -/
theorem graph_d1_zero (A : Set M.T) : (M.graph A).d1 ℚ = 0 := by
  apply LinearMap.ext
  intro x
  funext f
  exact isEmptyElim f

/-- 構成20.8 の H¹。二次の面が空なので C¹ を零次微分の像で割る。 -/
abbrev H1 (A : Set M.T) := Coker (M.graph A)

/-- 式 (20.4) の一次コホモロジー上の誘導写像。 -/
noncomputable def compareH1 (R : M.Candidate) (A : Set R.1.Class) :
    (M.quotient R).H1 A →ₗ[ℚ] M.H1 (R.1.proj ⁻¹' A) :=
  induced (M.visibleMap R A) (M.visibleMap_compatible R A)

/-- 式 (20.4) による一次の類の像を辺ごとの評価で計算できる。 -/
theorem compareH1_classOf (R : M.Candidate) (A : Set R.1.Class)
    (x : ((M.quotient R).graph A).E → ℚ) :
    M.compareH1 R A (classOf _ x) = classOf _ (pullEdge (M.visibleMap R A) x) := rfl

/-- 構成20.8 の安全性。空集合を含むすべての商支持部分集合で比較する。 -/
def Safe (R : M.Candidate) : Prop :=
  ∀ A : Set R.1.Class, Function.Bijective (M.compareH1 R A)

/-- 構成20.8 の安全性は指定された H¹ の線形写像自身が同型になる条件。 -/
theorem safe_iff_equiv (R : M.Candidate) :
    M.Safe R ↔ ∀ A : Set R.1.Class,
      ∃ e : (M.quotient R).H1 A ≃ₗ[ℚ] M.H1 (R.1.proj ⁻¹' A), e.toLinearMap = M.compareH1 R A := by
  constructor
  · exact fun h A => ⟨LinearEquiv.ofBijective _ (h A), rfl⟩
  · intro h A
    obtain ⟨e, he⟩ := h A
    rw [← he]
    exact e.bijective

/-- 全部分集合の判定を有限列挙に移す。集合の表示を選ぶ必要は判定の完全性の証明に限る。 -/
theorem safe_iff_finset (R : M.Candidate) :
    M.Safe R ↔ ∀ A : Finset R.1.Class, Function.Bijective (M.compareH1 R A) := by
  constructor
  · exact fun h A => h A
  · intro h A
    classical
    have e : (A.toFinset : Set R.1.Class) = A := Set.coe_toFinset A
    rw [← e]
    exact h _

/-- 構成20.8 の辺が存在しない可視範囲では H¹ が零となる。 -/
theorem h1_zero_of_no_edges (A : Set M.T) (h : IsEmpty (M.graph A).E) :
    Subsingleton (M.H1 A) := coker_subsingleton h

/-- 商の全頂点を同一視すると、どの範囲にも商辺が存在しない。 -/
theorem h1_top (A : Set (⊤ : Partition M.T).Class) :
    Subsingleton ((M.quotient ⊤).H1 A) := by
  exact (M.quotient ⊤).h1_zero_of_no_edges A ⟨fun e => by
    obtain ⟨hne, v, w, _, hv, hw⟩ := e.val.property
    exact hne (hv.symm.trans ((Partition.top_proj v w).trans hw))⟩

/-- 構成20.8 の空範囲の比較は両側で辺が空なので同型。 -/
theorem compareH1_empty (R : M.Candidate) :
    Function.Bijective (M.compareH1 R ∅) := by
  have h (N : Table.{u}) (A : Set N.T) (ha : ∀ t, t ∉ A) : Subsingleton (N.H1 A) :=
    N.h1_zero_of_no_edges A ⟨fun e => by
      obtain ⟨t, _, ht⟩ := e.property
      exact ha t ht⟩
  haveI := h (M.quotient R) ∅ (fun _ => id)
  haveI := h M (R.1.proj ⁻¹' ∅) (fun _ => id)
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

end SHIGURE.Coarsening.Table
