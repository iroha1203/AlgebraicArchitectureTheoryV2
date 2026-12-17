import Formal.SHIGURE.Part4.Ariadne.AffineRealRecovery
import Formal.SHIGURE.Part4.Ariadne.PinContextStrict

/-! # Exposing affine rows to an arbitrary exterior in Theorem 11.13 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))
variable (T : Edge V → A → A)
variable (K : Cells.{w,t,r,s} V) (c : K.F → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)
  (D : Layout K) (S : Set D.Candidate)

universe i j
variable {W : Type i} [Quiver.{j} W] (a : Edge W → Edge V) (b : W → V)

/-- Compute the entire shared relation by projecting all passing
evaluation rows on the specified names. -/
def sharedRows : Set (Edge W → A) :=
  Set.range (fun q : Rows T K c D S => q.val ∘ a)

/-- The shared object of Theorem 11.9 is the projected row. -/
theorem read_row (q : Repair (frame L R K c align) D S) :
    ((Pin.reading D L R c align S a b).obj q).value =
      (repairRows L R K c align D S q).val ∘ a := rfl

/-- Reading the actual arrow retains the full translation at each
shared vertex, even when the two readings of objects coincide. -/
theorem read_move {p q : Repair (frame L R K c align) D S} (f : p ⟶ q) (x : W) :
    arrow (Expose.label ((Pin.reading D L R c align S a b).map f) x) =
      shift k ((moveEquiv L R K c align D S p q f).val (b x)) :=
  reident_action L R K c align f (b x)

/-- The projected set contains exactly the corrections of actual
repairs. Given aligned face linear parts, no separate three-cell
coherence, fixed-face law or initial row is needed. -/
theorem read_range :
    Set.range (fun p : Repair (frame L R K c align) D S => Pin.value D L R c align p ∘ a) =
      sharedRows (table ∘ R) K c D S a :=
  (repairRows L R K c align D S).surjective.range_comp
    (fun q : Rows (table ∘ R) K c D S => q.val ∘ a)

/-- Arbitrary exterior groupoids test the same projected rows via
the strict composition of Theorem 11.9 and Proposition 11.10. -/
theorem rows_join {I : Type*} [Groupoid I]
    (g : I ⥤ Expose.Reading (Edge W → A) (W → Vertical (linear k A) (point k A))) :
    Nonempty (StrictPair.Pair (Pin.reading D L R c align S a b) g Set.univ Set.univ) ↔
      (sharedRows (table ∘ R) K c D S a ∩ Set.range (fun y => (g.obj y).value)).Nonempty := by
  rw [Pin.strict_reading_iff, read_range]

end SHIGURE.Ariadne.AffineTower
