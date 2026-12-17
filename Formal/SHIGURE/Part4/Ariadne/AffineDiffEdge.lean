import Formal.SHIGURE.Part4.Ariadne.AffineDiffCoordinates

/-! # Testing the edge differential in Theorem 11.13

## Implementation notes

The recursion in (11.3) needs only the linear action of the last
edge on the incoming correction. Subtracting the value at zero
computes that action from two table entries. Using the linear
part directly would require extra input beyond the table.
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

/-- Compute the path correction of (11.3) in travel order, adding
each edge label after transporting the accumulated vector. -/
def correctionTest (a : Edge V → A) {x : V} : ∀ {y : V}, Quiver.Path x y → A
  | _, .nil => 0
  | _, .cons p e => T ⟨_, _, e⟩ (correctionTest a p) - T ⟨_, _, e⟩ 0 + a ⟨_, _, e⟩

/-- For the reference maps of Theorem 11.13, the table recursion
recovers the actual kernel correction at the end of every path. -/
theorem correction_labels (a : (selection L R).C1) (p : Quiver.Path x y) :
    correctionTest (fun e x => R e x) (arrays L R (fun e : Edge V => e.2.1) a) p =
      label L R y ((selection L R).T a p) := by
  induction p with
  | nil => rw [correctionTest, Selection.T_nil, map_zero]
  | @cons y z p e ih =>
    change _ = label L R z ((selection L R).edgeRho ⟨y, z, e⟩ ((selection L R).T a p) +
      a ⟨y, z, e⟩)
    rw [correctionTest, ih, map_add]
    refine congrArg₂ (· + ·) ?_ rfl
    rw [edge L R ⟨y, z, e⟩, evaluate (R ⟨y, z, e⟩) (label L R y ((selection L R).T a p)),
      add_sub_cancel_right]

/-- Subtract the two path corrections at each face as in (11.3). -/
def edgeTest (a : Edge V → A) (f : K.F) :=
  correctionTest T a (K.left f) - correctionTest T a (K.right f)

/-- Reading the kernel labels commutes with the degree one differential
because both paths end at the designated target of the face. -/
theorem edge_labels (a : (selection L R).C1) :
    edgeTest (fun e x => R e x) K (arrays L R (fun e : Edge V => e.2.1) a) =
      arrays L R K.tgt ((selection L R).d1 K a) := by
  funext f
  rw [edgeTest, correction_labels, correction_labels, arrays_apply, Selection.d1_face, map_sub]

/-- Theorem 11.13. Table evaluations suffice for every column
of the degree one matrix. -/
theorem edge_test (a : Edge V → A) :
    edgeTest (fun e x => R e x) K a = diff1 L R K a := by
  obtain ⟨h, rfl⟩ := (arrays L R (fun e : Edge V => e.2.1)).surjective a
  rw [edge_labels, diff1_arrays]

end SHIGURE.Ariadne.AffineTower
