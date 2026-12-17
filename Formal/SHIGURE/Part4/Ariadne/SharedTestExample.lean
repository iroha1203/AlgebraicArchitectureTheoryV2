import Formal.SHIGURE.Part4.Ariadne.SharedTestObjects
import Formal.SHIGURE.Part4.Ariadne.SharedTestArrows
import Formal.SHIGURE.Part4.Ariadne.AssemblyVertexTest

/-! # Testing repeated edge and vertex occurrences in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory Assembly SharedTest CellExample
universe u
variable (k : Type u) [Field k]

/-- The actual scalar model of step 5 requires one coordinate per
vertex for all tests on the repeated closed cover. -/
def scalarRows (x : Quiver.SingleObj Bool) :
    List ((selection (Multiplicative k)).A x →ₗ[k] k) :=
  [(scalarLine k x).toLinearMap]

/-- Separation for those coordinates follows from the actual kernel
isomorphism of the two-loop example of Theorem 11.7. -/
theorem scalar_separates (x : Quiver.SingleObj Bool) (a b : (selection (Multiplicative k)).A x)
    (h : ∀ f ∈ scalarRows k x, f a = f b) : a = b :=
  (scalarLine k x).injective (h _ (List.mem_cons_self ..))

variable [DecidableEq k]

/-- Step 5. The finite edge test rejects precisely unequal public
values in the repeated cover, even with all permissions. -/
theorem shared_edge_test [Fintype (Edges (fun _ : Bool => repeatedChart k))] (a b : k) :
    edges (fun _ : Bool => repeatedChart k) (scalarRows k) (loopPair k a b) = true ↔ a = b :=
  (edges_iff _ _ (scalar_separates k) _).trans (loopPair_iff k a b)

/-- Step 5. Equality of the source and target objects cannot replace
the finite comparison of labels on a shared vertex. -/
theorem shared_vertex_test [Fintype (Vertices (fun _ : Bool => repeatedChart k))] (a b : k) :
    vertices (fun _ : Bool => repeatedChart k) (scalarRows k)
      (fun i => Fiber.label (repeatShift k (if i then a else b))) = true ↔ a = b :=
  (vertices_iff (fun _ : Bool => repeatedChart k) (scalarRows k) (scalar_separates k)
    (a := repeatGlue k 0) (b := repeatGlue k 0)
    (fun i => repeatShift k (if i then a else b))).trans (repeat_match_iff k a b)

end SHIGURE.Ariadne.ReferenceExample
