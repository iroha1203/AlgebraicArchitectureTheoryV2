import Formal.SHIGURE.Part5.Operations.CoverSheaf
import Mathlib.Topology.LocallyConstant.Basic

/-!
# 構成16.12　零遷移の状態と定数層の切断

## Implementation notes

§16.5 の被覆元と非空二重交差は連結だが、任意の開部分は連結とは限らない。
そこで一つの係数値を選ぶ代わりに、mathlib の局所定数関数で定数層の切断を表す。
開集合の包含に沿う制限は `LocallyConstant.comap` となる。
-/

open CategoryTheory TopologicalSpace
universe z u
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable (K : Cells.{z}) (M : Type u) [AddCommGroup M] (U : Opens (starSpace K))

/-- 構成16.12 の被覆の位相に関する API。開部分空間でも頂点と接続辺で
開性を判定できる。必要な接続辺の所属は `incident_mem` から従う。 -/
theorem isOpen_in_starSpace_iff (S : Set U) :
    IsOpen S ↔ ∀ (v : K.V) (hv : Sum.inl v ∈ U), ⟨Sum.inl v,hv⟩ ∈ S →
      ∀ (e : K.E) (he : Sum.inr e ∈ U), K.s e = v ∨ K.t e = v → ⟨Sum.inr e,he⟩ ∈ S := by
  rw [U.isOpenEmbedding'.isOpen_iff_image_isOpen, isOpen_starTopology_iff K]
  constructor
  · intro h v hv hs e he hi
    obtain ⟨x,hx,hxe⟩ := h v ⟨⟨_,hv⟩,hs,rfl⟩ ((edge_mem K e v).mpr hi)
    exact (Subtype.ext hxe : x = ⟨Sum.inr e,he⟩) ▸ hx
  · intro h v hv
    obtain ⟨⟨x,hx⟩,hs,hxv⟩ := hv
    change x = Sum.inl v at hxv
    subst x
    rintro (w | e) ha
    · rw [(vertex_mem K w v).mp ha]
      exact ⟨⟨_,hx⟩,hs,rfl⟩
    · have hi := (edge_mem K e v).mp ha
      have he := incident_mem K v hx e hi
      exact ⟨⟨_,he⟩,h v hx hs e he hi,rfl⟩

/-- 構成16.12 の定数係数の同定。本文の可換群と零遷移について、
各辺での状態の条件は任意の開集合上で局所定数性と同値になる。 -/
theorem stateLaw_zero_iff (p : U → M) :
    (stateLaw K (fun _ => (0 : M))).pred (U := U) p ↔ IsLocallyConstant p := by
  rw [stateLaw_iff]
  constructor
  · intro h s
    refine (isOpen_in_starSpace_iff K U _).mpr ?_
    intro v hv hs e he hi
    change p ⟨Sum.inr e,he⟩ ∈ s
    rcases hi with rfl | rfl
    · rw [(h e he).1 hv, add_zero]
      exact hs
    · rw [(h e he).2 hv]
      exact hs
  · intro h e he
    have eq (v : K.V) (hv : Sum.inl v ∈ U) (hi : K.s e = v ∨ K.t e = v) :
        p ⟨Sum.inr e,he⟩ = p ⟨Sum.inl v,hv⟩ :=
      (isOpen_in_starSpace_iff K U _).mp (h.isOpen_fiber (p ⟨Sum.inl v,hv⟩)) v hv rfl e he hi
    constructor
    · intro hs
      rw [add_zero]
      exact eq _ hs (.inl rfl)
    · exact fun ht => eq _ ht (.inr rfl)

/-- 構成16.12 の可換群を係数にとる定数層の切断との同値。
両向きの切断条件は `stateLaw_zero_iff` で解消する。 -/
def constantEquiv : States K (fun _ => (0 : M)) U ≃ LocallyConstant U M where
  toFun p := ⟨p.val, (stateLaw_zero_iff K M U _).mp p.property⟩
  invFun f := ⟨f, (stateLaw_zero_iff K M U f).mpr f.isLocallyConstant⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- 構成16.12 の `constantEquiv` は零遷移の切断の各点での値を保つ。 -/
theorem constantEquiv_apply (p : States K (fun _ => (0 : M)) U) (x : U) :
    constantEquiv K M U p x = stateAt K (fun _ => (0 : M)) p x := rfl

/-- 構成16.12 の `constantEquiv` の自然性。任意の開集合の包含について、
零遷移の層の制限が局所定数関数の制限に対応する。 -/
theorem constantEquiv_res {V : Opens (starSpace K)} (i : V ⟶ U)
    (p : States K (fun _ => (0 : M)) U) :
    constantEquiv K M V ((stateSheaf K (fun _ => (0 : M))).presheaf.map i.op p) =
      LocallyConstant.comap ((Opens.toTopCat (starSpace K)).map i).hom (constantEquiv K M U p) :=
  rfl

end SHIGURE.Diagnostic.Operation
