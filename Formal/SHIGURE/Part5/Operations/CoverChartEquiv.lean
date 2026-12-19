import Formal.SHIGURE.Part5.Operations.CoverChart

/-!
# 構成16.12　被覆元と交差上の切断の同定

## Implementation notes

大域切断が存在しないときにも交差ごとの原点を取れることが必要である。被覆元の頂点値と辺一点の値からの復元を別々に検査し、切断の存在を前提にしない。
-/

open CategoryTheory Opposite TopologicalSpace
universe z u
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable (K : Cells.{z}) {M : Type u} [AddCommGroup M] (ξ : K.E → M)
open Cech
variable (h : Simple K) (A : Region (star K))

/-- 構成16.12 の各非空領域における切断の原点表示は一意。空領域でも自明に単射。 -/
theorem ofValue_injective : Function.Injective (ofValue K ξ h A) := by
  intro q r he
  funext a
  obtain ⟨⟨x,hx⟩⟩ := a
  have hx' := congrArg (fun p => stateAt K ξ p ⟨x,hx⟩) he
  exact add_right_cancel hx'

/-- 構成16.12 の全ての局所切断が一つの値から得られる。単純性による交差の分類を使う。 -/
theorem ofValue_surjective : Function.Surjective (ofValue K ξ h A) := by
  intro p
  rcases star_region_cases K h A with h0 | ⟨v,hv⟩ | ⟨e,he⟩
  · refine ⟨0, states_ext K ξ fun x => ?_⟩
    exact ((show A.val.Nonempty from ⟨x.val,x.property⟩).ne_empty h0).elim
  · have hmem : Sum.inl v ∈ A.val := by rw [hv,vertex_mem]
    refine ⟨fun _ => stateAt K ξ p ⟨Sum.inl v,hmem⟩, states_ext K ξ ?_⟩
    rintro ⟨x,hx⟩
    rw [ofValue_apply]
    change x ∈ A.val at hx
    have ha := hx
    rw [hv] at ha
    cases x with
    | inl w =>
      obtain rfl := (vertex_mem K _ _).mp ha
      rw [offset_vertex,add_zero]
    | inr e =>
      rcases (edge_mem K e v).mp ha with rfl | rfl
      · rw [offset_source K ξ A e hmem]
        exact ((stateAt_law K ξ p e hx).1 hmem).symm
      · rw [offset_target K ξ h A e hmem,add_zero]
        exact ((stateAt_law K ξ p e hx).2 hmem).symm
  · have hmem : Sum.inr e ∈ A.val := by rw [he]; exact Set.mem_singleton _
    refine ⟨fun _ => stateAt K ξ p ⟨Sum.inr e,hmem⟩ - offset K ξ A (Sum.inr e),
      states_ext K ξ ?_⟩
    rintro ⟨x,hx⟩
    have heq : x = Sum.inr e := by
      change x ∈ A.val at hx
      rwa [he,Set.mem_singleton_iff] at hx
    subst x
    rw [ofValue_apply,sub_add_cancel]

/-- 構成16.12 の交差上の原点表示。各交差の単純性から切断への全単射を得る。 -/
def chart (h : Simple K) (A : Region (star K)) :
    sections (starCoeff K M) A ≃ States K ξ (regionOpen K A) :=
  Equiv.ofBijective (ofValue K ξ h A) ⟨ofValue_injective K ξ h A, ofValue_surjective K ξ h A⟩

/-- 構成16.12 の原点表示を各点で読む式。 -/
theorem chart_apply (q : sections (starCoeff K M) A) (x : regionOpen K A) :
    stateAt K ξ (chart K ξ h A q) x = q ⟨⟨x.val,x.property⟩⟩ + offset K ξ A x.val :=
  ofValue_apply K ξ h A q x

end SHIGURE.Diagnostic.Operation
