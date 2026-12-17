import Formal.SHIGURE.Part4.Ariadne.ReplacementVectorData

/-! # The common affine presentation receives actual local repairs -/

noncomputable section
namespace SHIGURE.Ariadne.Replacement
open Quiver AffineTower CategoryTheory
universe u v w t r s i j
variable {V : Type u} [Quiver.{v} V] {K : Cells.{u,v,r,s} V} {D : Layout K}
  {k : Type w} [Field k] {A : Type t} [AddCommGroup A] [Module k A]
  {R : Edge V → (A ≃ᵃ[k] A)} {c : K.F → A} {S : Set D.Candidate}
  {Y : Type i} [Quiver.{j} Y] {T : Cells Y} {M : Layout T}
  {Q : Edge Y → (A ≃ᵃ[k] A)} {d : T.F → A}
  {U W : Closed T} {σ : Set M.Candidate}

variable (C : Common D R c S M Q d σ U W)
  (P : Edge Y → (A ≃ᵃ[k] A))
  (a : ∀ f, (word Q (T.left f)).linear = (word Q (T.right f)).linear)
local notation "H" => frame P Q T d a
local notation "J" => U.inter W
variable (L : Edge V → (A ≃ᵃ[k] A))
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)

/-- The primitive face laws, fixed edges and permissions on the overlap
suffice to construct a permitted repair of the common presentation. -/
theorem vector_shared (x : LocalRepair H M.P J) (hx : Regional.Allowed M σ x) :
    vector C P a x ∈ Set.range (Pin.value D L R c align (S := S)) := by
  have hb (e : Edge V) : Pin.link C.map e ∈ (U.inter W).edges := by
    rw [← C.edges]
    exact ⟨e,rfl⟩
  have hz (e : Edge V) (h : x.op (Pin.link C.map e) = (selection P Q).base (Pin.link C.map e)) :
      vector C P a x e = 0 := by
    unfold vector
    dsimp only
    rw [h,base,sub_self]
  rw [Pin.mem_value_iff]
  refine ⟨?_,fun e he => hz e (x.fixed _ (C.fixed e he)),fun e he => ?_⟩
  · intro f
    let N : Edge Y → (A ≃ᵃ[k] A) := fun b => x.op b
    have h : Pin.applyValue R (vector C P a x) = N ∘ Pin.link C.map := by
      funext e
      rw [Pin.applyValue,← C.ref]
      exact (local_shift P a x (Pin.link C.map e)).symm
    rw [h, Pin.word_link, Pin.word_link]
    let check : Pin.Law Y A → Prop := fun w =>
      shift k w.2.2.2.2 * word N w.2.2.1 = word N w.2.2.2.1
    exact (congrArg check (C.law f)).mpr (x.face ⟨_,C.faces f⟩)
  · exact hz e.val (hx (Pin.candidateName D R c M Q d C.toRegion e)
      (hb e.val) (mt (C.permissions e).mp he))

/-- Restrict a permitted internal repair before projecting its coordinates.
The shared value lies in the required range even if no exterior extends it. -/
theorem vector_inside (x : StrictPair.allowed (values M H U) σ) :
    inside M H σ U W (vector C P a) x ∈ Set.range (Pin.value D L R c align (S := S)) := by
  apply vector_shared C P a L align
  intro e he hn
  exact (x.val.restrict_op (U.inter_left W) ⟨e.val,he⟩).trans
    (((allowed M H σ U x.val).mp x.property) e ((U.inter_left W).2.1 he) hn)

end SHIGURE.Ariadne.Replacement
