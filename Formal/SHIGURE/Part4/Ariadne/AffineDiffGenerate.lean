import Formal.SHIGURE.Part4.Ariadne.AffineDiffVertex
import Formal.SHIGURE.Part4.Ariadne.AffineDiffEdge
import Formal.SHIGURE.Part4.Ariadne.AffineDiffFace

/-! # All three generated matrices in Theorem 11.13 -/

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

/-- Generate the degree zero matrix without any derived data of the tower. -/
theorem vertex_matrix [Fintype V] [DecidableEq V] [Fintype (Edge V)] :
    tests b (vertexTest (fun e x => R e x)) =
      LinearMap.toMatrix (cellsBasis b V) (cellsBasis b (Edge V)) (diff0 L R) :=
  tests_eq b _ _ (vertex_test L R)

/-- Each edge column uses just the actual two words on every face. -/
theorem edge_matrix [Fintype (Edge V)] [DecidableEq (Edge V)] [Fintype K.F] :
    tests b (edgeTest (fun e x => R e x) K) =
      LinearMap.toMatrix (cellsBasis b (Edge V)) (cellsBasis b K.F) (diff1 L R K) :=
  tests_eq b _ _ (edge_test L R K)

/-- The last matrix evaluates the two signed scripts on every face column. -/
theorem face_matrix [Fintype K.F] [DecidableEq K.F] [Fintype K.G] :
    tests b (faceTest (fun e x => R e x) K) =
      LinearMap.toMatrix (cellsBasis b K.F) (cellsBasis b K.G) (diff2 L R K) :=
  tests_eq b _ _ (face_test L R K)

end SHIGURE.Ariadne.AffineTower
