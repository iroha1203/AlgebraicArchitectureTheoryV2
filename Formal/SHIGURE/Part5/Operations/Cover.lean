import Formal.SHIGURE.Part5.Operations.Graph
import Formal.SHIGURE.Part4.DeformationsObstructions.CechCoverData

/-!
# 構成16.12　交差グラフを実現する被覆

## Implementation notes

各頂点とその接続辺の集合を被覆元とする。頂点を含めることで孤立点も扱え、単純性により異なる二つの被覆元の交差は高々一点になる。
-/

open SHIGURE.Cech
universe z
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable (K : Cells.{z})

/-- 構成16.12 の頂点での被覆元。接続辺は向きを問わない。 -/
def star (v : K.V) : Set (K.V ⊕ K.E) :=
  {a | Sum.elim (fun x => x = v) (fun e => K.s e = v ∨ K.t e = v) a}

/-- 構成16.12 の被覆元にはその頂点だけが含まれる。 -/
theorem vertex_mem (x v : K.V) : Sum.inl x ∈ star K v ↔ x = v := Iff.rfl

/-- 構成16.12 の被覆元にはその頂点を端点とする全辺が含まれる。 -/
theorem edge_mem (e : K.E) (v : K.V) :
    Sum.inr e ∈ star K v ↔ K.s e = v ∨ K.t e = v := Iff.rfl

/-- 構成16.12 の全ての被覆元は非空。 -/
theorem star_nonempty (v : K.V) : (star K v).Nonempty :=
  ⟨Sum.inl v,rfl⟩

/-- 構成16.12 で全ての頂点と辺が被覆される。 -/
theorem star_cover : whole (star K) = Set.univ := by
  refine Set.eq_univ_of_forall ?_
  rintro (v | e)
  · exact Set.mem_iUnion.mpr ⟨v,rfl⟩
  · exact Set.mem_iUnion.mpr ⟨K.s e, (edge_mem K _ _).mpr (.inl rfl)⟩

/-- 構成16.12 の異なる被覆元の交差に属する点は、両頂点の間の辺である。 -/
theorem star_common {x y : K.V} (hne : x ≠ y) {a : K.V ⊕ K.E}
    (hx : a ∈ star K x) (hy : a ∈ star K y) :
    ∃ e, a = Sum.inr e ∧ ends K e = s(x,y) := by
  cases a with
  | inl v => exact (hne (((vertex_mem K _ _).mp hx).symm.trans ((vertex_mem K _ _).mp hy))).elim
  | inr e =>
    refine ⟨e,rfl,Sym2.eq_iff.mpr ?_⟩
    rcases (edge_mem K _ _).mp hx with hs | ht <;> rcases (edge_mem K _ _).mp hy with us | ut
    · exact (hne (hs.symm.trans us)).elim
    · exact .inl ⟨hs,ut⟩
    · exact .inr ⟨us,ht⟩
    · exact (hne (ht.symm.trans ut)).elim

/-- 構成16.12 の各辺に対応する非空二重交差の計算。 -/
theorem star_inter (h : Simple K) (e : K.E) :
    star K (K.s e) ∩ star K (K.t e) = {Sum.inr e} := by
  ext a
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨f,rfl,hf⟩ := star_common K (h.distinct e) hx hy
    exact congrArg Sum.inr (h.unique hf)
  · rintro rfl
    exact ⟨(edge_mem K _ _).mpr (.inl rfl),(edge_mem K _ _).mpr (.inr rfl)⟩

end SHIGURE.Diagnostic.Operation
