import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionRaised

/-! # Transferring coherent families through coordinate identifications -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z


/-- Changing coordinates on every stage commutes with recovery when
the projections and the transition maps intertwine the changes. -/
theorem transfer {G : Type u} {M : ℕ → Type v}
    {r : ∀ n, M (n+1) → M n} {p : ∀ n, G → M n}
    {G' : Type w} {M' : ℕ → Type t}
    {r' : ∀ n, M' (n+1) → M' n} {p' : ∀ n, G' → M' n}
    (g : G' ≃ G) (e : ∀ n, M' n ≃ M n)
    (hr : ∀ n x, e n (r' n x) = r n (e (n+1) x))
    (hp : ∀ n y, e n (p' n y) = p n (g y))
    (h : Recovers G M r p) : Recovers G' M' r' p' := by
  intro x hx
  obtain ⟨y,a,b⟩ := h (fun n => e n (x n)) (fun n =>
    (congrArg (e n) (hx n)).trans (hr n (x (n+1))))
  refine ⟨g.symm y,fun n => (e n).injective ?_,fun z hz => ?_⟩
  · rw [hp,g.apply_symm_apply,a]
  · apply g.injective
    rw [g.apply_symm_apply]
    exact b _ (fun n => (hp n z).symm.trans (congrArg (e n) (hz n)))

/-- Intertwining by equivalences preserves surjectivity. -/
theorem transfer_onto {A : Type u} {B : Type v} {A' : Type w} {B' : Type t}
    {f : A → B} {f' : A' → B'} (g : A' ≃ A) (e : B' ≃ B)
    (c : ∀ x, e (f' x) = f (g x)) (h : Function.Surjective f) :
    Function.Surjective f' := by
  intro y
  obtain ⟨x,hx⟩ := h (e y)
  exact ⟨g.symm x,e.injective ((c _).trans (by rw [g.apply_symm_apply,hx]))⟩

end SHIGURE.Exhaustion
