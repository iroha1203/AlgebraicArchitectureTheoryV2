import Formal.SHIGURE.Part4.Ariadne.AffineDiffCoordinates

/-! # Testing the vertex differential in Theorem 11.13 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))
variable {x y z : V}
variable (T : Edge V → A → A)
variable (K : Cells.{w,t,r,s} V)

/-- Subtract the transported source label from the target label.
The translation of the reference operation cancels. -/
def vertexTest (a : V → A) (e : Edge V) := a e.2.1 - (T e (a e.1) - T e 0)

/-- (11.3) in degree zero on the actual coefficient groups. -/
theorem vertex_labels (a : (selection L R).C0) :
    vertexTest (fun e x => R e x) (arrays L R id a) =
      arrays L R (fun e : Edge V => e.2.1) ((selection L R).d0 a) := by
  funext e
  change label L R e.2.1 (a e.2.1) - (R e (label L R e.1 (a e.1)) - R e 0) =
    label L R e.2.1 ((selection L R).d0 a e)
  rw [Selection.d0_edge, map_sub, edge, evaluate (R e) (label L R e.1 (a e.1)),
    add_sub_cancel_right]

/-- Theorem 11.13. Table evaluations suffice for every column
of the degree zero matrix. -/
theorem vertex_test (a : V → A) :
    vertexTest (fun e x => R e x) a = diff0 L R a := by
  obtain ⟨v, rfl⟩ := (arrays L R id).surjective a
  rw [vertex_labels, diff0_arrays]

end SHIGURE.Ariadne.AffineTower
