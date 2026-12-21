import Formal.SHIGURE.Part7.LocalReconstruction.SubmoduleTables

/-! # Recovering a partial operation on the entire submodule

## Implementation notes

Each graph table uses the whole ambient product as its index. A missing
output is permitted exactly at an inadmissible input. Linearity is required
only of positive graph entries, including entries at sums of tensors.
The function on the recovered submodule is constructed from unique existence.
-/

universe u

namespace SHIGURE.Reconstruction

/-- Primitive domain, inclusion and operation observations of Theorem 22.2a(1). -/
structure PartialTables (R M N : Type u) [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] where
  /-- The specified domain is itself given by all finite tests. -/
  domain : DomainTables R M
  /-- Positive and negative graph tests at every ambient argument. -/
  graph : Tables (fun _ : M × N => Prop)
  /-- There is an output exactly at each admitted tensor. -/
  defined (x : M) : domain.member.value x ↔ ∃ y, graph.value (x, y)
  /-- Two positive observations at one input have identical outputs. -/
  unique {x : M} {y z : N} : graph.value (x, y) → graph.value (x, z) → y = z
  /-- Additivity of the graph on its defined arguments. -/
  add {x x' : M} {y y' : N} :
    graph.value (x, y) → graph.value (x', y') → graph.value (x + x', y + y')
  /-- Closure under the simultaneous coefficient action. -/
  smul (r : R) {x : M} {y : N} : graph.value (x, y) → graph.value (r • x, r • y)

namespace PartialTables

noncomputable section

variable {R M N : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Test an actual value map on all ambient inputs. -/
def read (P : Submodule R M) (v : P →ₗ[R] N) : PartialTables R M N where
  domain := DomainTables.read P
  graph := Tables.read fun p => ∃ h : p.1 ∈ P, v ⟨p.1, h⟩ = p.2
  defined x := ⟨fun h => ⟨v ⟨x, h⟩, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
  unique := by
    rintro x y z ⟨h, a⟩ ⟨_, b⟩
    exact a.symm.trans b
  add := by
    rintro x x' y y' ⟨h, a⟩ ⟨h', b⟩
    exact ⟨P.add_mem h h', (map_add v ⟨x, h⟩ ⟨x', h'⟩).trans (congrArg₂ (· + ·) a b)⟩
  smul r := by
    rintro x y ⟨h, a⟩
    exact ⟨P.smul_mem r h, (map_smul v r ⟨x, h⟩).trans (congrArg (r • ·) a)⟩

variable (F : PartialTables R M N)

/-- Each admissible argument has an observed output. -/
theorem exists_value (x : F.domain.native) : ∃ y, F.graph.value (x.val, y) :=
  (F.defined x).mp x.property

/-- The original domain carries a unique linear value map. -/
def value : F.domain.native →ₗ[R] N where
  toFun x := (F.exists_value x).choose
  map_add' x y := F.unique (F.exists_value (x + y)).choose_spec
    (F.add (F.exists_value x).choose_spec (F.exists_value y).choose_spec)
  map_smul' r x := F.unique (F.exists_value (r • x)).choose_spec
    (F.smul r (F.exists_value x).choose_spec)

/-- Every observed output agrees with this map, including all negative
observations in the undefined part of the ambient module. -/
theorem graph_iff (x : M) (y : N) :
    F.graph.value (x, y) ↔ ∃ h : x ∈ F.domain.native, F.value ⟨x, h⟩ = y := by
  constructor
  · intro t
    have h := (F.defined x).mpr ⟨y, t⟩
    exact ⟨h, F.unique (F.exists_value ⟨x, h⟩).choose_spec t⟩
  · rintro ⟨h, rfl⟩
    exact (F.exists_value ⟨x, h⟩).choose_spec

/-- A direct test of the partial graph on the zero submodule. Only one
input is admitted, and it cannot take the value one. -/
theorem zero_tests (R : Type u) [CommRing R] [Nontrivial R] :
    let F := read (DomainTables.zeroTable R).native
      (0 : (DomainTables.zeroTable R).native →ₗ[R] R)
    F.graph.value (0, 0) ∧ ¬ F.graph.value (0, 1) ∧ ∀ y, ¬ F.graph.value (1, y) := by
  intro F
  have h : F.graph.value (0, 0) := ⟨(DomainTables.zeroTable R).native.zero_mem, rfl⟩
  refine ⟨h, fun e => zero_ne_one (F.unique h e), ?_⟩
  intro y hy
  exact one_ne_zero (show (1 : R) = 0 from (F.defined 1).mpr ⟨y, hy⟩)

/-- A positive graph test for the recovered value of a defined argument. -/
theorem graph_value (x : F.domain.native) : F.graph.value (x.val, F.value x) :=
  (F.exists_value x).choose_spec

/-- Graph equality recovers the original inclusion and the domain table. -/
@[ext] theorem ext {G H : PartialTables R M N}
    (h : ∀ x y, G.graph.value (x, y) ↔ H.graph.value (x, y)) : G = H := by
  have hd : G.domain = H.domain := by
    apply DomainTables.ext
    intro x
    rw [G.defined, H.defined]
    exact exists_congr (h x)
  have hg : G.graph = H.graph := Tables.ext fun p => propext (h p.1 p.2)
  cases G
  cases H
  cases hd
  cases hg
  rfl

/-- Simplification removes reading followed by value recovery on the original submodule. -/
@[simp] theorem value_read (P : Submodule R M) (v : P →ₗ[R] N) :
    (read P v).value = v := by
  apply LinearMap.ext
  intro x
  exact (read P v).unique ((read P v).graph_value x) ⟨x.property, rfl⟩

/-- Simplification cancels both conversions and leaves the original graph and domain. -/
@[simp] theorem read_value : read F.domain.native F.value = F :=
  ext fun x y => (F.graph_iff x y).symm

/-- Reconstruction of the full domain together with its restricted linear map. -/
def equiv (R M N : Type u) [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] :
    (Σ P : Submodule R M, P →ₗ[R] N) ≃ PartialTables R M N where
  toFun p := read p.1 p.2
  invFun G := ⟨G.domain.native, G.value⟩
  left_inv := by
    rintro ⟨P, v⟩
    exact congrArg (fun w : P →ₗ[R] N => (⟨P, w⟩ : Σ U : Submodule R M, U →ₗ[R] N))
      (value_read P v)
  right_inv := read_value

end

end PartialTables

end SHIGURE.Reconstruction
