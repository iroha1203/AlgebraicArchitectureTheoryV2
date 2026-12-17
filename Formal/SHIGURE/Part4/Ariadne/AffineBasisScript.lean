import Formal.SHIGURE.Part4.Ariadne.AffineBasisStep

/-! # Reading full rewrite scripts in Theorem 11.13 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))
variable {x y z : V}
variable (T : Edge V → A → A)
variable (K : Cells.{w,t,r,s} V) (c : K.F → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)
variable {a b : Quiver.Path x y}

/-- Accumulate the actual comparison vectors by table operations.
No coherence or linear alignment is needed to run this calculation. -/
def replay : ∀ {d : Quiver.Path x y}, Script K.toFaces a d → A
  | _, @Quiver.Path.nil _ .(K.toFaces.steps x y) _ => 0
  | _, @Quiver.Path.cons _ .(K.toFaces.steps x y) _ _ _ l e =>
    offset T K c e + replay l

/-- Theorem 11.13. Replay recovers the whole composite even when
the two scripts of a three-cell give different results. -/
theorem replay_table (l : Script K.toFaces a b) :
    arrow ((frame L R K c align).paste l) = shift k (replay (table ∘ R) K c l) := by
  induction l with
  | nil =>
    change (1 : A ≃ᵃ[k] A) = shift k 0
    apply AffineEquiv.ext
    intro z
    exact (zero_add z).symm
  | cons l e ih =>
    change arrow ((frame L R K c align).move e * (frame L R K c align).paste l) = _
    rw [arrow_mul, ih, offset_table, replay]
    exact (AffineEquiv.constVAdd_add k A _ _).symm

/-- The raw comparisons agree precisely when the two replay vectors
agree. In particular evaluation of the composites at zero suffices. -/
theorem coherent_iff_replay :
    (frame L R K c align).Coherent ↔
      ∀ g, replay (table ∘ R) K c (K.upper g) = replay (table ∘ R) K c (K.lower g) := by
  rw [← paste_apply_iff_coherent]
  apply forall_congr'
  intro g
  simp only [replay_table, shift_apply]
  exact ⟨fun h => add_right_cancel (h 0), fun h z => congrArg (· + z) h⟩

/-- The table test for the actual comparisons also decides whether
the defect is a cocycle in the given complex. -/
theorem replay_iff_closed :
    (∀ g, replay (table ∘ R) K c (K.upper g) = replay (table ∘ R) K c (K.lower g)) ↔
      (selection L R).d2 K (frame L R K c align).delta = 0 :=
  (coherent_iff_replay L R K c align).symm.trans (frame L R K c align).coherent_iff

end SHIGURE.Ariadne.AffineTower
