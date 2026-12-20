import Formal.SHIGURE.Part6.RepairObservation.Conservation.ShearOrders
import Mathlib.Algebra.Module.ZMod

/-! # Degree-zero invariance for the shear of Example 21.18

## Implementation notes

The two vertex planes give four parameters. The one-dimensional
stabilizer is read from the actual automorphism group of a repair
in full scope and pulled back by the original scope inclusion.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation.Shear
open Quiver AffineTower RoundTrip

local notation "𝓡" => selection (ops shear) (ops shear)
local notation "lin" => scalar (ops shear) (ops shear)

/-- At full scope neither vertex nor any edge label is constrained. -/
theorem all_vertices (a : (𝓡).C0) : a ∈ design.C0 𝓡 Set.univ :=
  ⟨funext fun i => (show i.val ∈ (∅ : Set Vertex) from i.property).elim,
    funext fun e => (show e.val ∈ (∅ : Set (Edge Vertex)) from e.property).elim,
    fun e he => (he (Set.mem_univ e)).elim⟩

/-- The ambient vertex group is two independent coefficient planes. -/
def vertexChart : Freeze.vertices design F lin Set.univ ≃ₗ[F] (Vertex → A) :=
  (LinearEquiv.ofTop _ (top_unique (fun a _ => all_vertices a))).trans
    (arrays (ops shear) (ops shear) id)

/-- The four parameters are present before taking any kernel. -/
theorem vertex_dimension : Module.finrank F (Freeze.vertices design F lin Set.univ) = 4 := by
  letI : Finite Vertex := finite_cells.vertices
  have h : Nat.card Vertex = 2 := Nat.card_eq_two_iff.mpr
    ⟨.s, .t, (fun e => nomatch e), Set.eq_univ_of_forall (by
      rintro (_|_)
      · exact .inl rfl
      · exact .inr rfl)⟩
  apply dimension_of_order
  rw [Nat.card_congr vertexChart.toEquiv, Nat.card_fun, h, plane_card]
  rfl

/-- The unchanged operation tuple is an actual full repair. -/
def reference : Repairs shear Set.univ :=
  (pairs shear Set.univ).symm ⟨(0,0), fun _ => rfl, fun _ => rfl⟩

/-- Degree-zero cohomology read through the actual shear automorphisms. -/
def additive : (Freeze.vertexD design F lin Set.univ).ker ≃+ F :=
  AddEquiv.toMultiplicative.symm
    (reference.autH0Equiv.symm.trans (shearAut Set.univ reference))

/-- Over the prime field the same additive identification is linear. -/
def fullFixed : (Freeze.vertexD design F lin Set.univ).ker ≃ₗ[F] F :=
  { additive with map_smul' := ZMod.map_smul additive }

/-- The actual degree-zero group is F₃, for every permission set. -/
def fixed (S : Set design.Candidate) : (Freeze.vertexD design F lin S).ker ≃ₗ[F] F :=
  (unchangedH0 design S F lin).trans fullFixed

/-- The identification commutes with enlargement to the full scope. -/
theorem fixed_apply (S : Set design.Candidate) (b : (Freeze.vertexD design F lin S).ker) :
    fixed S b = fullFixed (unchangedH0 design S F lin b) := rfl

/-- The dimension of the stabilizing labels stays one even in the empty scope. -/
theorem fixed_dimension (S : Set design.Candidate) :
    Module.finrank F (Freeze.vertexD design F lin S).ker = 1 :=
  (fixed S).finrank_eq.trans (Module.finrank_self F)

end SHIGURE.Ariadne.Conservation.Shear
