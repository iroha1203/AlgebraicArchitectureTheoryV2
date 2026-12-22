import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveTensorGraphs
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleGraphs
import Mathlib.Algebra.Algebra.Prod

/-! # Tests of scalar extension graphs and linear comparison graphs

## Implementation notes

Theorem 22.2a(3) imposes naturality on all operation graphs and
linearity on comparison graphs. A constant graph on the integer module
is natural at every algebra. Testing at zero over the base ring detects
the nonzero constant and separates these two requirements.
-/

namespace SHIGURE.Reconstruction.ProjectiveTests.LinearWitnesses

open CategoryTheory
open scoped TensorProduct

noncomputable section

/-- The addition, zero and scalar tables of the integer module. -/
def integral : ModuleGraphs.Local ℤ := ModuleGraphs.Local.read (ModuleCat.of ℤ ℤ)

/-- Its actual assembled module, with the operations recovered from the tables. -/
abbrev M : ModuleCat ℤ := integral.assemble

/-- The original generator, viewed on the carrier of the assembled table. -/
def generator : M := (1 : ℤ)

/-- Recovering the operations does not identify the generator with the zero reading. -/
theorem generator_ne_zero : generator ≠ 0 := by
  intro h
  exact (one_ne_zero : (1 : ℤ) ≠ 0) (h.trans (ModuleGraphs.Data.read_zero (ModuleCat.of ℤ ℤ)))

/-- The scalar extension uses the module structure supplied by the
test algebra. This also fixes the choice over an integer base. -/
abbrev Fiber {R : Type} [CommRing R] (N : ModuleCat R) (S : Type) [CommRing S] [Algebra R S] :=
  S ⊗[R] N

/-- The point of a test algebra supplied by an element of the base module. -/
def entry {R : Type} [CommRing R] (N : ModuleCat R) (S : Type)
    [CommRing S] [Algebra R S] (m : N) : Fiber N S :=
  (1 : S) ⊗ₜ[R] m

/-- The point over the zero element is zero on every test algebra. -/
theorem entry_zero {R : Type} [CommRing R] (N : ModuleCat R) (S : Type)
    [CommRing S] [Algebra R S] : entry N S 0 = 0 :=
  TensorProduct.tmul_zero _ _

/-- The given base element is retained under every algebra homomorphism. -/
theorem push_entry {R : Type} [CommRing R] (N : ModuleCat R) {S T : Type}
    [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] (f : S →ₐ[R] T) (m : N) :
    push N f (entry N S m) = entry N T m := by
  rw [entry, entry, push_tmul, map_one]

/-- The base algebra itself detects the original module element. -/
private theorem entry_ne_zero {R : Type} [CommRing R] (N : ModuleCat R)
    (m : N) (h : m ≠ 0) : entry N R m ≠ 0 := by
  intro e
  apply h
  simpa only [entry, TensorProduct.lid_tmul, one_smul, map_zero] using
    congrArg (TensorProduct.lid R N) e

/-- A nonzero module entry remains nonzero at the base test. -/
theorem tensor_ne_zero (m : M) (h : m ≠ 0) : (1 : ℤ) ⊗ₜ[ℤ] m ≠ 0 :=
  entry_ne_zero M m h

/-- A raw graph with one constant value over each scalar algebra. -/
def constantGraph (m : M) : Graph M M :=
  Graph.ofValues (fun A _ => entry M A m) (fun f _ => push_entry M f m)

/-- The graph has the same prescribed constant on every algebra. -/
theorem constantGraph_apply (m : M) (S : Type) [CommRing S] [Algebra ℤ S] (x : Fiber M S) :
    (constantGraph m).app S x = entry M S m :=
  Graph.app_ofValues (M := M) (N := M) (fun A _ => entry M A m)
    (fun f _ => push_entry M f m) (CommAlgCat.of ℤ S) x

/-- The base point and its product-algebra lift give compatible singleton
values, and changing only the proposed base point violates naturality. -/
theorem graph_test :
    (∃ G : Graph M M, G.app (ℤ × ℤ) 0 = 0 ∧ G.app ℤ 0 = 0) ∧
    ¬ ∃ G : Graph M M, G.app (ℤ × ℤ) 0 = 0 ∧ G.app ℤ 0 = (1 : ℤ) ⊗ₜ[ℤ] generator := by
  refine ⟨⟨constantGraph 0, ?_, ?_⟩, ?_⟩
  · rw [constantGraph_apply, entry_zero]
  · rw [constantGraph_apply, entry_zero]
  rintro ⟨G, h, he⟩
  have e := G.natural (AlgHom.fst ℤ ℤ ℤ) 0
  rw [h, map_zero, he] at e
  exact tensor_ne_zero generator generator_ne_zero e.symm

/-- Linear graphs necessarily take zero to zero, excluding the natural
nonzero constant family. -/
theorem linear_graph_test :
    (∃ G : LinearGraph M M, G.graph.app ℤ 0 = 0) ∧
    ¬ ∃ G : LinearGraph M M, G.graph = constantGraph generator := by
  refine ⟨⟨LinearGraph.read (𝟙 M), map_zero ((LinearGraph.read (𝟙 M)).testMap ℤ)⟩, ?_⟩
  rintro ⟨G, h⟩
  have e : G.graph.app ℤ 0 = 0 := map_zero (G.testMap ℤ)
  rw [h, constantGraph_apply] at e
  exact tensor_ne_zero generator generator_ne_zero e

end

end SHIGURE.Reconstruction.ProjectiveTests.LinearWitnesses
