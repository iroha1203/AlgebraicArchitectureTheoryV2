import Formal.SHIGURE.Part4.Ariadne.AffineDiffGenerate
import Formal.SHIGURE.Part4.Ariadne.AffineDiffRelative

/-! # Restriction of the generated matrices in Theorem 11.13 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))
variable {x y z : V}
variable (T : Edge V → A → A)
variable (K : Cells.{w,t,r,s} V)
variable {ι : Type*} (b : Module.Basis ι k A) [Fintype ι] [DecidableEq ι]

variable (P : Closed K)

/-- The first generated matrix acts on relative inputs as the
translation map of Theorem 11.7. No fixed row has been discarded. -/
theorem read_vertex [Fintype V] [DecidableEq V] [Fintype (Edge V)]
    (a : Space.G0 k P (selection L R)) :
    Matrix.toLin (cellsBasis b V) (cellsBasis b (Edge V))
        (tests b (vertexTest (fun e x => R e x))) (arrays L R id a.val) =
      arrays L R (fun e : Edge V => e.2.1) (Space.globalD0 k (scalar L R) P a).val := by
  rw [vertex_matrix L R, Matrix.toLin_toMatrix, diff0_relative L R K P a]

/-- Recover the linear term of the actual relative repair equation. -/
theorem read_edge [Fintype (Edge V)] [DecidableEq (Edge V)] [Fintype K.F]
    (a : Space.G1 k P (selection L R)) :
    Matrix.toLin (cellsBasis b (Edge V)) (cellsBasis b K.F)
        (tests b (edgeTest (fun e x => R e x) K))
        (arrays L R (fun e : Edge V => e.2.1) a.val) =
      arrays L R K.tgt (Space.globalD1 k (scalar L R) P a).val := by
  rw [edge_matrix L R, Matrix.toLin_toMatrix, diff1_relative L R K P a]

/-- Recover the relative script differential including all fixed rows. -/
theorem read_face [Fintype K.F] [DecidableEq K.F] [Fintype K.G]
    (a : Space.G2 k P (selection L R)) :
    Matrix.toLin (cellsBasis b K.F) (cellsBasis b K.G)
        (tests b (faceTest (fun e x => R e x) K)) (arrays L R K.tgt a.val) =
      arrays L R K.finish (Space.globalD2 k (scalar L R) P a).val := by
  rw [face_matrix L R, Matrix.toLin_toMatrix, diff2_relative L R K P a]

end SHIGURE.Ariadne.AffineTower
