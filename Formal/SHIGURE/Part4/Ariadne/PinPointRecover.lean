import Formal.SHIGURE.Part4.Ariadne.PinPointCriterion

/-! # Recovering an actual shared repair from vector tests -/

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

/-- The face equations and the two zero tests give a repair
in Definition 11.4. No hypothesis is made about the existence
of a compatible internal repair. -/
theorem mem_value_iff :
    v ∈ Set.range (value D L R c align (S := S)) ↔
    (∀ f, shift k (c f) * word (applyValue R v) (K.left f) =
      word (applyValue R v) (K.right f)) ∧
    (∀ e ∈ D.P.edges, v e = 0) ∧
    (∀ e : D.Candidate, e ∉ S → v e.val = 0) := by
  constructor
  · rintro ⟨q, rfl⟩
    exact value_laws D L R c align q
  · rintro ⟨hf, hp, hs⟩
    have hzero (e : Edge V) (h : v e = 0) : encode L R v e = 0 := by
      change (label L R e.2.1).symm (v e) = 0
      rw [h, map_zero]
    have ok : encode L R v ∈ D.C1 (selection L R) S :=
      ⟨funext fun e => hzero e.val (hp e.val e.property),
        fun e he => hzero e.val (hs e he)⟩
    let sol : Solution (frame L R K c align) D S :=
      ⟨⟨encode L R v, ok⟩, ((frame L R K c align).adjusted_iff (encode L R v)).mp (by
        rw [adjusted_encode]
        exact hf)⟩
    refine ⟨sol.realize, ?_⟩
    have h : sol.realize.coord = encode L R v := (sol.realize.coord_unique _ rfl).symm
    funext e
    change label L R e.2.1 (sol.realize.coord e) = _
    rw [h]
    exact (label L R e.2.1).apply_symm_apply _

end SHIGURE.Ariadne.Pin
