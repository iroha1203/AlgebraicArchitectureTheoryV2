import Formal.SHIGURE.Part5.Operations.Cover
import Mathlib.Topology.Connected.Basic

/-!
# 構成16.12　連結な開被覆とその交差グラフ

## Implementation notes

§16.5 の被覆を、頂点の最小開近傍がその頂点と接続辺からなる有限空間で実現する。
離散位相では辺を持つ被覆元の連結性が失われる。頂点と辺の直和には他の位相も
入り得るため、以下では選んだ位相を明示して mathlib の開集合と連結性を使う。
-/

universe u
namespace SHIGURE.Diagnostic.Operation
variable (K : Cells.{u})

/-- 構成16.12 の被覆に用いる位相。定義16.1 の頂点と辺の接続関係から構成する。 -/
def starTopology : TopologicalSpace (K.V ⊕ K.E) where
  IsOpen U := ∀ v, Sum.inl v ∈ U → star K v ⊆ U
  isOpen_univ _ _ := Set.subset_univ _
  isOpen_inter _ _ hU hW v hv := Set.subset_inter (hU v hv.1) (hW v hv.2)
  isOpen_sUnion _ h v hv := by
    obtain ⟨U, hU, hvU⟩ := Set.mem_sUnion.mp hv
    exact (h U hU v hvU).trans (Set.subset_sUnion_of_mem hU)

/-- 構成16.12 の位相の API。各頂点の最小開近傍による開集合の判定。 -/
theorem isOpen_starTopology_iff (U : Set (K.V ⊕ K.E)) :
    @IsOpen _ (starTopology K) U ↔ ∀ v, Sum.inl v ∈ U → star K v ⊆ U := Iff.rfl

/-- 構成16.12 の各被覆元は頂点の開近傍を与える。孤立点も含む。 -/
theorem isOpen_star (v : K.V) : @IsOpen _ (starTopology K) (star K v) := by
  refine (isOpen_starTopology_iff K _).mpr ?_
  intro x hx
  rw [(vertex_mem K x v).mp hx]

/-- §16.5 の被覆元の連結性。頂点を含む開集合が被覆元全体を含むことから従う。 -/
theorem isConnected_star (v : K.V) : @IsConnected _ (starTopology K) (star K v) := by
  refine ⟨star_nonempty K v, ?_⟩
  intro U W hU hW hcover hmeetU hmeetW
  rcases hcover ((vertex_mem K v v).mpr rfl) with hv | hv
  · obtain ⟨a, ha, haW⟩ := hmeetW
    exact ⟨a, ha, (isOpen_starTopology_iff K U).mp hU v hv ha, haW⟩
  · obtain ⟨a, ha, haU⟩ := hmeetU
    exact ⟨a, ha, haU, (isOpen_starTopology_iff K W).mp hW v hv ha⟩

/-- §16.5 の交差グラフの同定。単純性は構成16.12 の仮定で、自己隣接を除く。 -/
theorem adj_iff_star_inter (h : Simple K) (x y : K.V) :
    (graph K).Adj x y ↔ x ≠ y ∧ (star K x ∩ star K y).Nonempty := by
  constructor
  · intro hxy
    refine ⟨hxy.ne, ?_⟩
    obtain ⟨e, he⟩ := (adj_iff K h x y).mp hxy
    have he' : K.s e = x ∧ K.t e = y ∨ K.s e = y ∧ K.t e = x := Sym2.eq_iff.mp he
    rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [star_inter K h e]
      exact Set.singleton_nonempty _
    · rw [Set.inter_comm, star_inter K h e]
      exact Set.singleton_nonempty _
  · rintro ⟨hne, a, hx, hy⟩
    obtain ⟨e, _, he⟩ := star_common K hne hx hy
    exact (adj_iff K h x y).mpr ⟨e, he⟩

/-- §16.5 の非空二重交差の連結性。構成16.12 の単純性から異なる頂点の間の
辺が一意に定まる。同じ頂点を二度選んだ場合も含む。 -/
theorem isConnected_star_inter (h : Simple K) {x y : K.V}
    (hne : (star K x ∩ star K y).Nonempty) :
    @IsConnected _ (starTopology K) (star K x ∩ star K y) := by
  by_cases hxy : x = y
  · rw [hxy, Set.inter_self]
    exact isConnected_star K y
  letI := starTopology K
  refine ⟨hne, Set.Subsingleton.isPreconnected ?_⟩
  rintro a ⟨hax, hay⟩ b ⟨hbx, hby⟩
  obtain ⟨e, rfl, he⟩ := star_common K hxy hax hay
  obtain ⟨f, rfl, hf⟩ := star_common K hxy hbx hby
  exact congrArg Sum.inr (h.unique (he.trans hf.symm))

/-- §16.5 の三重交差は相異なる三頂点に対するもの。構成16.12 の各辺には
端点が二つしかないため、三つの被覆元に共通する点はない。 -/
theorem star_triple_eq_empty {x y z : K.V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    star K x ∩ star K y ∩ star K z = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro a ⟨⟨hx, hy⟩, hz⟩
  obtain ⟨e, rfl, he⟩ := star_common K hxy hx hy
  have he' : K.s e = x ∧ K.t e = y ∨ K.s e = y ∧ K.t e = x := Sym2.eq_iff.mp he
  rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ((edge_mem K e z).mp hz).elim hxz hyz
  · exact ((edge_mem K e z).mp hz).elim hyz hxz

end SHIGURE.Diagnostic.Operation
