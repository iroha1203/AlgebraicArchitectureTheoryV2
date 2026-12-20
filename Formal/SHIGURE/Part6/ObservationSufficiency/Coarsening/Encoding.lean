import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Selection
import Mathlib.Data.List.OfFn

/-!
# 定理20.9　行順が与えられない有限表から固定元を区別する

## Implementation notes

具体的な行順がない場合は、原始表と分割の対を同じ番号付けで符号化する。
分割だけの符号化では、原始表を保たない置換も許すことになる。原始表を含む符号の
一致からは、二つの番号付けの差が求める自己同型になることを復元できる。
-/

namespace SHIGURE.Coarsening.Table

universe u

section Entries

variable {X Y : Type u} {m n : ℕ}

/-- 有限な二項関係を指定した行・列の順で二値表にする。 -/
def entries (i : Fin m ≃ X) (j : Fin n ≃ Y) (p : X → Y → Prop)
    [∀ x y, Decidable (p x y)] : List (List Bool) :=
  List.ofFn fun x => List.ofFn fun y => decide (p (i x) (j y))

/-- 同じ位置での値が一致すれば、二つの番号付けの差が関係を両方向に保つ。 -/
theorem entries_eq {i k : Fin m ≃ X} {j l : Fin n ≃ Y} {p q : X → Y → Prop}
    [∀ x y, Decidable (p x y)] [∀ x y, Decidable (q x y)]
    (h : entries i j p = entries k l q) (x : X) (y : Y) :
    p x y ↔ q (i.symm.trans k x) (j.symm.trans l y) := by
  have e := congrFun (List.ofFn_injective (congrFun (List.ofFn_injective h) (i.symm x))) (j.symm y)
  change decide (p (i (i.symm x)) (j (j.symm y))) =
    decide (q (k (i.symm x)) (l (j.symm y))) at e
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at e
  exact ⟨fun hp => of_decide_eq_true (e.symm.trans (decide_eq_true hp)),
    fun hq => of_decide_eq_true (e.trans (decide_eq_true hq))⟩

/-- 分割の成分について符号の一致を輸送の等式に戻す。 -/
theorem entries_partition {i k : Fin m ≃ X} {P Q : Partition X}
    (h : entries i i P.rel.r = entries k k Q.rel.r) :
    P.transport (i.symm.trans k) = Q := by
  apply Partition.ext
  intro x y
  obtain ⟨v, rfl⟩ := (i.symm.trans k).surjective x
  obtain ⟨w, rfl⟩ := (i.symm.trans k).surjective y
  exact (P.rel_transport _ v w).symm.trans (entries_eq h v w)

end Entries

variable (M : Table.{u})

/-- 構成20.8 の三つの集合の番号付け。全通りを有限計算で列挙するための型。 -/
abbrev Labels :=
  (Fin (Fintype.card M.S) ≃ M.S) × (Fin (Fintype.card M.T) ≃ M.T) ×
    (Fin (Fintype.card M.V) ≃ M.V)

/-- 定理20.9 の原始表と一つの候補の符号。reading のグラフ、辺、支持、二分割の順。 -/
def encode (R : M.Candidate) (i : M.Labels) : List (List (List Bool)) :=
  [entries i.1 i.2.1 (fun s t => M.read s = t), entries i.2.2 i.2.2 M.edge,
    entries i.2.2 i.2.1 M.support, entries i.2.1 i.2.1 R.1.rel.r, entries i.2.2 i.2.2 R.2.rel.r]

/-- 定理20.9 の原始条件を符号の一致から復元する。分割を運ぶ自己同型が存在する。 -/
theorem iso_of_encode_eq {R Q : M.Candidate} {i j : M.Labels}
    (h : M.encode R i = M.encode Q j) : ∃ a : M.Iso M, a.transport R = Q := by
  simp only [encode, List.cons.injEq, and_true] at h
  obtain ⟨hr, he, hs, ht, hv⟩ := h
  let a : M.Iso M := {
    s := i.1.symm.trans j.1
    t := i.2.1.symm.trans j.2.1
    v := i.2.2.symm.trans j.2.2
    read := fun x => ((entries_eq hr x (M.read x)).mp rfl).symm
    edge := entries_eq he
    support := entries_eq hs }
  exact ⟨a, Prod.ext (entries_partition ht) (entries_partition hv)⟩

/-- 全番号付けで得られる一つの候補の符号の集合。 -/
def encodings (R : M.Candidate) : Finset (List (List (List Bool))) :=
  Finset.univ.image (M.encode R)

/-- 番号付けが存在するので、符号の有限集合は非空。 -/
theorem encodings_nonempty (R : M.Candidate) : (M.encodings R).Nonempty := by
  refine Trunc.recOnSubsingleton (Fintype.truncEquivFin M.S) fun s => ?_
  refine Trunc.recOnSubsingleton (Fintype.truncEquivFin M.T) fun t => ?_
  refine Trunc.recOnSubsingleton (Fintype.truncEquivFin M.V) fun v => ?_
  let i : M.Labels := (s.symm, t.symm, v.symm)
  exact ⟨M.encode R i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

/-- 原始表と候補の辞書式最小の符号。具体的な番号付けを外から受け取らない。 -/
def leastCode (R : M.Candidate) : List (List (List Bool)) :=
  (M.encodings R).min' (M.encodings_nonempty R)

/-- 最小の符号は実際にいずれかの番号付けで得られる。 -/
theorem leastCode_realized (R : M.Candidate) : ∃ i, M.encode R i = M.leastCode R := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp
    (show M.leastCode R ∈ M.encodings R from Finset.min'_mem _ _)
  exact ⟨i, hi⟩

/-- 定理20.9 では固定元の上で最小の符号が単射になる。 -/
theorem leastCode_injective :
    Function.Injective (fun R : M.fixedCandidates => M.leastCode R.val) := by
  intro R Q h
  obtain ⟨i, hi⟩ := M.leastCode_realized R.val
  obtain ⟨j, hj⟩ := M.leastCode_realized Q.val
  obtain ⟨a, ha⟩ := M.iso_of_encode_eq (hi.trans (h.trans hj.symm))
  exact Subtype.ext ((((M.mem_fixedCandidates _).mp R.property).2 a).symm.trans ha)

end SHIGURE.Coarsening.Table
