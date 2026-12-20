import Formal.SHIGURE.Part5.Geometry.IndicatorRead

/-!
# 補題D.2　全支持と値が異なるときの可視閉路辺

## Implementation notes

付録D.3 の進行方向を表す添字から、定義16.1 の実際の可視辺への同値を作る。
進行方向をそのまま辺の向きにすると、最後の辺で頂点順の符号が失われる。
そこで両端を頂点順に並べ、三頂点以上あることから並べ替え後の単射性を示す。
評価値には一致関係だけを使うので、幾何点での評価を任意の関数 a に一般化する。
-/

universe v
noncomputable section
namespace SHIGURE.Diagnostic.Indicator

variable {r : ℕ}

/-- 補題D.2 の頂点数から、二歩で出発点に戻る場合を除く。閉路辺の単射性に使う。 -/
private theorem two_steps_ne (j : Vertex r) : j + 1 + 1 ≠ j := by
  intro e
  have hz : (1 : Vertex r) + 1 = 0 :=
    add_left_cancel ((add_assoc j 1 1).symm.trans (e.trans (add_zero j).symm))
  have h₁ : 1 < count r := by unfold count; omega
  have h₂ : 1 + 1 < count r := by unfold count; omega
  rw [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂,
    Fin.val_zero] at hz
  contradiction

/-- 補題D.2 の閉路辺を、単体の骨格の頂点順で表す。両端の相異は頂点数から従う。 -/
private def sortedEdge (j : Vertex r) : Edge r :=
  if h : j < j + 1 then ⟨(j, j + 1), h⟩
  else ⟨(j + 1, j), lt_of_le_of_ne (le_of_not_gt h) (fun e =>
    two_steps_ne j ((congrArg (· + 1) e).trans e))⟩

/-- 補題D.2 の交差生成の API。各閉路辺の Source は並べ替えた一辺だけに属する。 -/
private theorem mem_edge_iff (j : Vertex r) (e : Edge r) :
    some j ∈ (support r).e e ↔ sortedEdge j = e := by
  rcases e with ⟨⟨x, y⟩, hxy⟩
  change (some j ∈ atVertex x ∧ some j ∈ atVertex y) ↔ _
  rw [some_mem, some_mem]
  constructor
  · rintro ⟨hx, hy⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (lt_irrefl _ hxy).elim
    · exact dif_pos hxy
    · exact dif_neg (not_lt_of_ge hxy.le)
    · exact (lt_irrefl _ hxy).elim
  · intro he
    have hp := congrArg Subtype.val he
    unfold sortedEdge at hp
    split at hp <;> simp only [Prod.mk.injEq] at hp
    · exact ⟨.inl hp.1, .inr hp.2⟩
    · exact ⟨.inr hp.1, .inl hp.2⟩

/-- 補題D.2 の三頂点以上の閉路では、頂点順が逆の二辺も同一視されない。 -/
private theorem sortedEdge_injective : Function.Injective (sortedEdge (r := r)) := by
  intro j k e
  have hp := congrArg Subtype.val e
  unfold sortedEdge at hp
  split_ifs at hp <;> simp only [Prod.mk.injEq] at hp
  · exact hp.1
  · exact (two_steps_ne j ((congrArg (· + 1) hp.2).trans hp.1.symm)).elim
  · exact (two_steps_ne j ((congrArg (· + 1) hp.1).trans hp.2.symm)).elim
  · exact hp.2

variable {W : Type v} (a : Source r → W) (i : Value a) (h : i.2.val ≠ a none)

include h in
/-- 補題D.2 の全支持と異なる値の可視性。仮定 h で全支持の Source を除く。 -/
private theorem seen_some (V : Set (Source r))
    (hv : ∃ s ∈ V, s ∈ labelSet (Scalar.data (readings a)).value
      (diagram a).q (diagram a).surj i) :
    ∃ j, some j ∈ V ∧ a (some j) = i.2.val := by
  obtain ⟨_ | j, hs, he⟩ := (seen_iff a i V).mp hv
  · exact (h he.symm).elim
  · exact ⟨j, hs, he⟩

include h in
/-- 補題D.2 の全支持と異なる値では、各可視頂点はその値を持つ閉路辺の端点である。 -/
theorem vertex_incident (x : ((diagram a).visible i).V) :
    ∃ j : Vertex r, a (some j) = i.2.val ∧ (j = x.val ∨ j + 1 = x.val) := by
  obtain ⟨j, hj, he⟩ := seen_some a i h (atVertex x.val) x.property
  exact ⟨j, he, (some_mem _ _).mp hj⟩

include h in
/-- 補題D.2 の全支持と異なる値では、三角形の異なる二辺に共通する Source がない。 -/
theorem isEmpty_visible_faces : IsEmpty ((diagram a).visible i).F := by
  constructor
  intro f
  obtain ⟨j, hj, _⟩ := seen_some a i h ((support r).f f.val) f.property
  have h₁ := (mem_edge_iff j ((cells r).e01 f.val)).mp ((mono r).first _ hj)
  have h₂ := (mem_edge_iff j ((cells r).e02 f.val)).mp ((mono r).middle _ hj)
  exact f.val.property.2.ne (congrArg (cells r).t (h₁.symm.trans h₂))

/-- 補題D.2 の閉路辺の可視性。添字の条件が可視性の証人を与える。 -/
private def toVisible (j : {j : Vertex r // a (some j) = i.2.val}) :
    ((diagram a).visible i).E :=
  ⟨sortedEdge j.val, (seen_iff a i _).mpr
    ⟨some j.val, (mem_edge_iff _ _).mpr rfl, j.property⟩⟩

/-- 補題D.2 の全支持と異なる値の辺の同定。全射性に本文の値の相異 h を使う。 -/
def cycleEquiv (h : i.2.val ≠ a none) :
    {j : Vertex r // a (some j) = i.2.val} ≃ ((diagram a).visible i).E :=
  Equiv.ofBijective (toVisible a i) (by
    constructor
    · intro j k e
      exact Subtype.ext (sortedEdge_injective (congrArg Subtype.val e))
    · intro e
      obtain ⟨j, hj, he⟩ := seen_some a i h ((support r).e e.val) e.property
      exact ⟨⟨j, he⟩, Subtype.ext ((mem_edge_iff _ _).mp hj)⟩)

/-- 補題D.2 の一周和に使う cycleEquiv の始点。全支持と異なる値で頂点順を読む。 -/
theorem cycleEquiv_s (j : {j : Vertex r // a (some j) = i.2.val}) :
    (((diagram a).visible i).s (cycleEquiv a i h j)).val =
      if j.val < j.val + 1 then j.val else j.val + 1 := by
  change (sortedEdge j.val).val.1 = _
  unfold sortedEdge
  split <;> rfl

/-- 補題D.2 の一周和に使う cycleEquiv の終点。全支持と異なる値で頂点順を読む。 -/
theorem cycleEquiv_t (j : {j : Vertex r // a (some j) = i.2.val}) :
    (((diagram a).visible i).t (cycleEquiv a i h j)).val =
      if j.val < j.val + 1 then j.val + 1 else j.val := by
  change (sortedEdge j.val).val.2 = _
  unfold sortedEdge
  split <;> rfl

end SHIGURE.Diagnostic.Indicator
