import Formal.SHIGURE.Part4.Ariadne.AffineDiffCoordinates
import Formal.SHIGURE.Part4.Ariadne.AffineBasisScript

/-! # Testing the face differential in Theorem 11.13

## Implementation notes

Replay accepts arbitrary face labels. Using it directly for both scripts
allows the test to run on every basis vector, including those for which
the two scripts give distinct values. Requiring coherent comparisons
as input would exclude these columns.
-/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))
variable {x y z : V}
variable (T : Edge V → A → A)
variable (K : Cells.{w,t,r,s} V)
variable {p q : Quiver.Path x y}

/-- The two orientations in Construction 11.2 use the same suffix
transport and opposite signs on any face cochain. -/
theorem offset_labels (a : (selection L R).C2 K) (e : Step K.toFaces p q) :
    offset (table ∘ R) K (arrays L R K.tgt a) e =
      label L R y (Frame.weight (selection L R) (K := K) a e) := by
  cases e with
  | positive f _ w => exact carry_label L R w (a f)
  | negative f _ w =>
    change -carry (table ∘ R) w (label L R (K.tgt f) (a f)) =
      label L R y (-(selection L R).rho w (a f))
    rw [map_neg]
    exact congrArg Neg.neg (carry_label L R w (a f))

/-- Replay adds the last comparison on the left. Commutativity in
the input space identifies this with the signed sum of Construction 11.2. -/
theorem replay_labels (a : (selection L R).C2 K) (l : Script K.toFaces p q) :
    replay (table ∘ R) K (arrays L R K.tgt a) l =
      label L R y (Frame.total (selection L R) (K := K) a l) := by
  induction l with
  | nil => exact (map_zero (label L R y)).symm
  | cons l e ih =>
    change offset (table ∘ R) K (arrays L R K.tgt a) e +
        replay (table ∘ R) K (arrays L R K.tgt a) l =
      label L R y (Frame.total (selection L R) (K := K) a l +
        Frame.weight (selection L R) (K := K) a e)
    rw [offset_labels, ih, map_add, add_comm]

/-- Evaluate the degree two differential of Construction 11.2 at
each three-cell by two runs of the table calculation. -/
def faceTest (a : K.F → A) (g : K.G) :=
  replay T K a (K.upper g) - replay T K a (K.lower g)

/-- The two signed sums are read at the same terminal vertex,
so their difference recovers the label of the original differential. -/
theorem face_labels (a : (selection L R).C2 K) :
    faceTest (table ∘ R) K (arrays L R K.tgt a) =
      arrays L R K.finish ((selection L R).d2 K a) := by
  funext g
  rw [faceTest, arrays_apply, Selection.d2_apply, Frame.sum_apply, Frame.sum_apply,
    map_sub, replay_labels, replay_labels]

/-- Theorem 11.13. Evaluations of the reference operations suffice
for every column of the degree two matrix over the given field. -/
theorem face_test (a : K.F → A) :
    faceTest (fun e x => R e x) K a = diff2 L R K a := by
  change faceTest (table ∘ R) K a = _
  obtain ⟨v, rfl⟩ := (arrays L R K.tgt).surjective a
  rw [face_labels, diff2_arrays]

end SHIGURE.Ariadne.AffineTower
