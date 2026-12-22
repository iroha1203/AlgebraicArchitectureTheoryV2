import Formal.SHIGURE.Part7.LocalReconstruction.FiniteTables
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-! # All-algebra test tables on scalar extensions of arbitrary modules

## Implementation notes

Theorem 22.2a(3) first specifies the input and output modules. At every
algebra the table records the graph on the actual scalar extensions.
The structure requires only naturality. A second structure tests linearity
for comparisons. Naturality at the base ring and linearity on each test
suffice to recover their entire module Hom, without assumptions on ranks.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests

open CategoryTheory
open scoped TensorProduct

noncomputable section

variable {R : Type u} [CommRing R] {M N P : ModuleCat.{u} R}
  {S T U : Type u} [CommRing S] [CommRing T] [CommRing U]
  [Algebra R S] [Algebra R T] [Algebra R U]

/-- Extension of a point along an arbitrary algebra homomorphism. -/
def push (M : ModuleCat.{u} R) (f : S →ₐ[R] T) :
    S ⊗[R] M →ₗ[R] T ⊗[R] M :=
  TensorProduct.map f.toLinearMap LinearMap.id

/-- Simp pushes a pure tensor forward by applying the algebra map to its coefficient. -/
@[simp] theorem push_tmul (f : S →ₐ[R] T) (s : S) (m : M) :
    push M f (s ⊗ₜ[R] m) = f s ⊗ₜ[R] m := rfl

/-- Simp removes the identity pushforward and leaves the tensor point. -/
@[simp] theorem push_id (x : S ⊗[R] M) : push M (AlgHom.id R S) x = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul s m => rfl
  | add x y hx hy => rw [map_add, hx, hy]

/-- Successive changes of the test are extension along the composite. -/
theorem push_comp (f : S →ₐ[R] T) (g : T →ₐ[R] U) (x : S ⊗[R] M) :
    push M (g.comp f) x = push M g (push M f x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul s m => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- Scalar extension of an arbitrary linear comparison commutes with extension of test points. -/
theorem push_map (f : S →ₐ[R] T) (k : M ⟶ N) (x : S ⊗[R] M) :
    push N f (k.hom.baseChange S x) = k.hom.baseChange T (push M f x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul s m => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The raw graphs for all algebra tests, with no free frames or coefficient sections. -/
structure Graph (M N : ModuleCat.{u} R) where
  /-- Finite parts of the original graph on each actual module of test points. -/
  table : MapTable (fun A : CommAlgCat.{u} R => A ⊗[R] M) (fun A => A ⊗[R] N)
  /-- All algebra changes preserve the singleton readings. -/
  naturality {A B : CommAlgCat.{u} R} (f : A →ₐ[R] B) (x : A ⊗[R] M) :
    push N f (table.apply A x) = table.apply B (push M f x)

namespace Graph

/-- Recover one output on an arbitrary test algebra. -/
def app (G : Graph M N) (S : Type u) [CommRing S] [Algebra R S] :
    S ⊗[R] M → S ⊗[R] N :=
  G.table.apply (CommAlgCat.of R S)

/-- The singleton membership biconditional holds at every fixed algebra. -/
theorem graph_iff (G : Graph M N) (A : CommAlgCat.{u} R) (x : A ⊗[R] M) (y : A ⊗[R] N) :
    G.table.graph A x y ↔ G.app A x = y := G.table.graph_iff _ _ _

/-- Pointwise equality determines the whole family of finite graph readings. -/
@[ext] theorem ext {G K : Graph M N}
    (h : ∀ (A : CommAlgCat.{u} R) (x : A ⊗[R] M), G.app A x = K.app A x) : G = K := by
  have e : G.table = K.table := MapTable.ext h
  cases G
  cases K
  cases e
  rfl

/-- Functoriality applies to algebras presented on their original types. -/
theorem natural (G : Graph M N) (f : S →ₐ[R] T) (x : S ⊗[R] M) :
    push N f (G.app S x) = G.app T (push M f x) :=
  G.naturality (A := CommAlgCat.of R S) (B := CommAlgCat.of R T) f x

/-- Construct a table by restricting independently supplied values to finite observations. -/
def ofValues (v : ∀ A : CommAlgCat.{u} R, A ⊗[R] M → A ⊗[R] N)
    (h : ∀ {A B : CommAlgCat.{u} R} (f : A →ₐ[R] B) (x : A ⊗[R] M),
      push N f (v A x) = v B (push M f x)) : Graph M N where
  table := MapTable.read v
  naturality f x := by
    rw [MapTable.apply_read, MapTable.apply_read]
    exact h f x

/-- Simp evaluates a graph constructed from test values by applying the original family. -/
@[simp] theorem app_ofValues (v : ∀ A : CommAlgCat.{u} R, A ⊗[R] M → A ⊗[R] N)
    (h : ∀ {A B : CommAlgCat.{u} R} (f : A →ₐ[R] B) (x : A ⊗[R] M),
      push N f (v A x) = v B (push M f x)) (A : CommAlgCat.{u} R) (x : A ⊗[R] M) :
    (ofValues v h).app A x = v A x :=
  MapTable.apply_read v A x

/-- Relational composition over the whole intermediate scalar extension. -/
def comp (G : Graph M N) (K : Graph N P) : Graph M P where
  table := G.table.comp K.table
  naturality f x := by
    rw [MapTable.apply_comp, MapTable.apply_comp, K.naturality, G.naturality]

/-- Simp evaluates a composite by two successive applications on the same algebra. -/
@[simp] theorem comp_app (G : Graph M N) (K : Graph N P) (S : Type u)
    [CommRing S] [Algebra R S] (x : S ⊗[R] M) :
    (G.comp K).app S x = K.app S (G.app S x) :=
  MapTable.apply_comp G.table K.table (CommAlgCat.of R S) x

end Graph

/-- The original linear-comparison tests, without any inverse requirement. -/
@[ext] structure LinearGraph (M N : ModuleCat.{u} R) where
  /-- All finite graph tests on actual scalar extensions. -/
  graph : Graph M N
  /-- Additivity is imposed on every test algebra. -/
  add (A : CommAlgCat.{u} R) (x y : A ⊗[R] M) :
    graph.app A (x + y) = graph.app A x + graph.app A y
  /-- All test-algebra scalars are included. -/
  smul (A : CommAlgCat.{u} R) (a : A) (x : A ⊗[R] M) :
    graph.app A (a • x) = a • graph.app A x

namespace LinearGraph

/-- Every module map supplies a natural linear comparison graph, also across ranks. -/
def read (k : M ⟶ N) : LinearGraph M N where
  graph := Graph.ofValues (fun A => k.hom.baseChange A) (fun f x => push_map f k x)
  add A x y := by simp only [Graph.app_ofValues, map_add]
  smul A a x := by simp only [Graph.app_ofValues, map_smul]

/-- Simp evaluates a read linear graph by applying the scalar extension of the module map. -/
@[simp] theorem read_app (k : M ⟶ N) (S : Type u) [CommRing S] [Algebra R S] (x : S ⊗[R] M) :
    (read k).graph.app S x = k.hom.baseChange S x :=
  Graph.app_ofValues (fun A => k.hom.baseChange A) (fun f x => push_map f k x)
    (CommAlgCat.of R S) x

/-- The independent singleton values give an actual linear map at each test. -/
def testMap (G : LinearGraph M N) (S : Type u) [CommRing S] [Algebra R S] :
    S ⊗[R] M →ₗ[S] S ⊗[R] N where
  toFun := G.graph.app S
  map_add' := G.add (CommAlgCat.of R S)
  map_smul' := G.smul (CommAlgCat.of R S)

/-- Evaluate on the base ring and identify both trivial scalar extensions. -/
def assemble (G : LinearGraph M N) : M ⟶ N :=
  ModuleCat.ofHom ((TensorProduct.lid R N).toLinearMap.comp
    ((G.testMap R).comp (TensorProduct.lid R M).symm.toLinearMap))

/-- The base test sends each original generator to its assembled image. -/
theorem base_test (G : LinearGraph M N) (m : M) :
    G.graph.app R (1 ⊗ₜ[R] m) = 1 ⊗ₜ[R] G.assemble m :=
  ((TensorProduct.lid R N).symm_apply_apply (G.graph.app R (1 ⊗ₜ[R] m))).symm

/-- The graph is the scalar extension of the assembled map at every algebra. -/
theorem testMap_eq (G : LinearGraph M N) (S : Type u) [CommRing S] [Algebra R S] :
    G.testMap S = G.assemble.hom.baseChange S := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul s m =>
    have h := G.graph.natural (Algebra.ofId R S) (1 ⊗ₜ[R] m)
    rw [base_test, push_tmul, push_tmul, map_one] at h
    have e : G.testMap S (1 ⊗ₜ[R] m) = 1 ⊗ₜ[R] G.assemble m := h.symm
    rw [show s ⊗ₜ[R] m = s • ((1 : S) ⊗ₜ[R] m) by rw [TensorProduct.smul_tmul', smul_eq_mul,
        mul_one], map_smul, e, map_smul, LinearMap.baseChange_tmul]

/-- The base evaluation recovers an independently supplied module map. -/
theorem assemble_read (k : M ⟶ N) : (read k).assemble = k := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change TensorProduct.lid R N ((read k).graph.app R (1 ⊗ₜ[R] x)) = k x
  rw [read_app, LinearMap.baseChange_tmul, TensorProduct.lid_tmul, one_smul]

/-- All finite comparison readings are recovered with the full set of test scalars. -/
theorem read_assemble (G : LinearGraph M N) : read G.assemble = G := by
  apply LinearGraph.ext
  apply Graph.ext
  intro A x
  rw [read_app, ← G.testMap_eq]
  rfl

/-- Theorem 22.2a(3). The comparison class is exactly the original module Hom. -/
def equiv (M N : ModuleCat.{u} R) : (M ⟶ N) ≃ LinearGraph M N :=
  ⟨read, assemble, assemble_read, read_assemble⟩

/-- The Hom correspondence preserves relational composition of all the
finite linear comparison tables, including maps between different ranks. -/
theorem graph_comp (G : LinearGraph M N) (K : LinearGraph N P) :
    (read (G.assemble ≫ K.assemble)).graph = G.graph.comp K.graph := by
  apply Graph.ext
  intro A x
  rw [read_app, ModuleCat.hom_comp, LinearMap.baseChange_comp, LinearMap.comp_apply,
    ← G.testMap_eq, ← K.testMap_eq, Graph.comp_app]
  rfl

end LinearGraph

end

end SHIGURE.Reconstruction.ProjectiveTests
