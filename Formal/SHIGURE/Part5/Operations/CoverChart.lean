import Formal.SHIGURE.Part5.Operations.CoverSheaf
import Formal.SHIGURE.Part5.Operations.CoverRegion
import Formal.SHIGURE.Part5.Operations.CoverCoeff

/-!
# 構成16.12　交差上の原点表示

## Implementation notes

被覆元では頂点の値、辺一点のときは辺の値を原点表示に使う。非空・空で切断型を分けず、非空性の証明だけを引数とする関数にしたので、空交差への制限が一意に定まる。辺の値に移る際には領域が始点を含む場合にだけ遷移を足す。
-/

open CategoryTheory Opposite TopologicalSpace
universe z u
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable (K : Cells.{z}) {M : Type u} [AddCommGroup M] (ξ : K.E → M)
open Cech
variable (h : Simple K) (A : Region (star K))

/-- 構成16.12 の各交差は開集合。頂点を含む交差はその被覆元に一致する。 -/
def regionOpen : Opens (starSpace K) :=
  ⟨A.val, (isOpen_starTopology_iff K _).mpr fun _ hv =>
    (star_region_eq_of_vertex_mem K (A := A) hv).ge⟩

/-- 構成16.12 の交差の開集合への包含は元の集合の包含。 -/
theorem mem_regionOpen (x : K.V ⊕ K.E) : x ∈ regionOpen K A ↔ x ∈ A.val := Iff.rfl

/-- 構成16.12 の領域の原点から各点への平行移動。 -/
def offset : K.V ⊕ K.E → M := by
  classical
  exact Sum.elim (fun _ => 0) fun e => if Sum.inl (K.s e) ∈ A.val then ξ e else 0

/-- 構成16.12 の頂点はその被覆元の原点表示を用いる。 -/
theorem offset_vertex (v : K.V) : offset K ξ A (.inl v) = 0 := rfl

/-- 構成16.12 の始点から辺への平行移動。 -/
theorem offset_source (e : K.E) (hs : Sum.inl (K.s e) ∈ A.val) :
    offset K ξ A (.inr e) = ξ e := by
  classical
  exact if_pos hs

/-- 構成16.12 で始点を含まなければ辺の値は原点表示のまま。 -/
theorem offset_other (e : K.E) (hs : Sum.inl (K.s e) ∉ A.val) :
    offset K ξ A (.inr e) = 0 := by
  classical
  exact if_neg hs

include h in
/-- 構成16.12 の終点では辺の表示と一致する。単純性から両端点は異なる。 -/
theorem offset_target (e : K.E) (ht : Sum.inl (K.t e) ∈ A.val) :
    offset K ξ A (.inr e) = 0 := by
  apply offset_other
  rw [star_region_eq_of_vertex_mem K ht,vertex_mem]
  exact h.distinct e

/-- 構成16.12 の原点表示を切断に戻す。構成16.12 の単純性で両端の条件が両立する。 -/
def ofValue (h : Simple K) (A : Region (star K)) (q : sections (starCoeff K M) A) :
    States K ξ (regionOpen K A) :=
  ⟨fun x => q ⟨⟨x.val,x.property⟩⟩ + offset K ξ A x.val,
    (stateLaw_iff K ξ _).mpr fun e _ =>
      ⟨fun hs => by dsimp only; rw [offset_source K ξ A e hs,offset_vertex,add_zero],
       fun ht => by dsimp only; rw [offset_target K ξ h A e ht,offset_vertex]⟩⟩

/-- 構成16.12 の原点表示の点ごとの復元式。 -/
theorem ofValue_apply (q : sections (starCoeff K M) A) (x : regionOpen K A) :
    stateAt K ξ (ofValue K ξ h A q) x = q ⟨⟨x.val,x.property⟩⟩ + offset K ξ A x.val := rfl

end SHIGURE.Diagnostic.Operation
