import Formal.SHIGURE.Part4.Ariadne.PinContextRegion

/-! # Restriction of actual affine repairs in Proposition 11.10 -/

noncomputable section
namespace SHIGURE.Ariadne.Pin
open Quiver AffineTower
universe u v w t r s i j
variable {V : Type u} [Quiver.{v} V]
variable {K : Cells.{u,v,r,s} V} (D : Layout K)
variable {k : Type w} [Field k] {A : Type t} [AddCommGroup A] [Module k A]
  (L R : Edge V → (A ≃ᵃ[k] A)) (c : K.F → A) (v : Edge V → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)
variable {x y : V}
variable {S : Set D.Candidate} (p : Repair (frame L R K c align) D S)
variable {Y : Type i} [Quiver.{j} Y] {T : Cells Y}
  (M : Layout T) (P Q : Edge Y → (A ≃ᵃ[k] A)) (d : T.F → A)
  (matchQ : ∀ f, (word Q (T.left f)).linear = (word Q (T.right f)).linear)

variable (C : Region D R c M Q d) {U : Set M.Candidate}

/-- The same named shared candidate in the larger region. -/
def candidateName (e : D.Candidate) : M.Candidate :=
  ⟨link C.map e.val, C.candidate e.val e.property⟩

/-- At any fixed scope on the shared presentation, all actual
internal repairs restrict to permitted shared values. No common
name for internal candidates is required. -/
theorem shared_value
    (same : ∀ e : D.Candidate, candidateName D R c M Q d C e ∈ U ↔ e ∈ S)
    (q : Repair (frame P Q T d matchQ) M U) :
    value M P Q d matchQ q ∘ link C.map ∈ Set.range (value D L R c align (S := S)) := by
  obtain ⟨hf, hp, hs⟩ := value_laws M P Q d matchQ q
  rw [mem_value_iff]
  refine ⟨?_, fun e he => hp _ (C.fixed e he),
    fun e he => hs (candidateName D R c M Q d C e) (mt (same e).mp he)⟩
  intro f
  let N := applyValue Q (value M P Q d matchQ q)
  have h : applyValue R (value M P Q d matchQ q ∘ link C.map) = N ∘ link C.map := by
    funext e
    change shift k _ * R e = shift k _ * Q (link C.map e)
    rw [Function.comp_apply, C.ref]
  rw [h, word_link, word_link]
  let check : Law Y A → Prop := fun w =>
    shift k w.2.2.2.2 * word N w.2.2.1 = word N w.2.2.2.1
  exact (congrArg check (C.law f)).mpr (hf (C.face f))

end SHIGURE.Ariadne.Pin
