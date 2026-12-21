import Formal.SHIGURE.Part7.LocalReconstruction.FiniteTables
import Mathlib.Algebra.Module.Submodule.LinearMap

/-! # Finite membership and inclusion tables for tensor domains

## Implementation notes

The input module can be the full tensor of an arbitrary context. We keep
finite tables of membership and of the inclusion graph on all ambient
inputs. The two tables agree at singletons. Additive and scalar closure
refer to the actual module reconstructed from the carrier declarations.
-/

universe u

namespace SHIGURE.Reconstruction

/-- Primitive data for a relation or a partial domain, with no submodule
or generating family specified in the data. -/
structure DomainTables (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] where
  /-- Every finite family of membership tests. -/
  member : Tables (fun _ : M => Prop)
  /-- All finite observations of the inclusion graph. -/
  inclusion : Tables (fun _ : M × M => Prop)
  /-- A positive inclusion test identifies the ambient element of an admitted input. -/
  agrees (x y : M) : inclusion.value (x, y) ↔ member.value x ∧ x = y
  /-- The zero tensor is included. -/
  zero : member.value 0
  /-- The sum of included tensors is included. -/
  add (x y : M) : member.value x → member.value y → member.value (x + y)
  /-- Closure under every coefficient. -/
  smul (r : R) (x : M) : member.value x → member.value (r • x)

namespace DomainTables

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

/-- Read membership and inclusion on the actual ambient module. -/
def read (P : Submodule R M) : DomainTables R M where
  member := Tables.read fun x => x ∈ P
  inclusion := Tables.read fun p => p.1 ∈ P ∧ p.1 = p.2
  agrees _ _ := Iff.rfl
  zero := P.zero_mem
  add _ _ := P.add_mem
  smul r _ := P.smul_mem r

/-- The actual submodule obtained from the primitive conditions. -/
def native (D : DomainTables R M) : Submodule R M where
  carrier := {x | D.member.value x}
  zero_mem' := D.zero
  add_mem' {x y} := D.add x y
  smul_mem' r x := D.smul r x

/-- Positive and negative membership agree on every tensor. -/
theorem member_iff (D : DomainTables R M) (x : M) :
    D.member.value x ↔ x ∈ D.native := Iff.rfl

/-- The recovered inclusion has one output on its domain and none elsewhere. -/
theorem inclusion_iff (D : DomainTables R M) (x y : M) :
    D.inclusion.value (x, y) ↔ ∃ t : D.native, t.val = x ∧ D.native.subtype t = y := by
  rw [D.agrees]
  exact ⟨fun ⟨h, e⟩ => ⟨⟨x, h⟩, rfl, e⟩, fun ⟨t, e, h⟩ =>
    ⟨e ▸ (show D.member.value t.val from t.property), e.symm.trans h⟩⟩

/-- A table accepting only the zero coefficient. Membership is specified
by the test itself before constructing the submodule. -/
def zeroTable (R : Type u) [CommRing R] : DomainTables R R where
  member := Tables.read fun x => x = 0
  inclusion := Tables.read fun p => p.1 = 0 ∧ p.1 = p.2
  agrees _ _ := Iff.rfl
  zero := rfl
  add x y hx hy := (congrArg₂ (· + ·) (show x = 0 from hx) (show y = 0 from hy)).trans
    (zero_add _)
  smul r x hx := (congrArg (r • ·) (show x = 0 from hx)).trans (smul_zero r)

/-- The zero input is admitted. The value one fails both as an input and
as a proposed inclusion output for zero. -/
theorem zero_tests (R : Type u) [CommRing R] [Nontrivial R] :
    (0 : R) ∈ (zeroTable R).native ∧ (1 : R) ∉ (zeroTable R).native ∧
      (zeroTable R).inclusion.value (0, 0) ∧ ¬ (zeroTable R).inclusion.value (0, 1) :=
  ⟨rfl, (show (1 : R) ≠ 0 from one_ne_zero), ⟨rfl, rfl⟩,
    fun h => zero_ne_one (((zeroTable R).agrees _ _).mp h).2⟩

/-- Membership alone determines every observation of the inclusion as well. -/
@[ext] theorem ext {D E : DomainTables R M}
    (h : ∀ x, D.member.value x ↔ E.member.value x) : D = E := by
  have hm : D.member = E.member := Tables.ext fun x => propext (h x)
  have hi : D.inclusion = E.inclusion := by
    apply Tables.ext
    rintro ⟨x, y⟩
    exact propext ((D.agrees x y).trans ((and_congr (h x) Iff.rfl).trans (E.agrees x y).symm))
  cases D
  cases E
  cases hm
  cases hi
  rfl

/-- Simplification removes reading followed by assembly, leaving the original submodule. -/
@[simp] theorem native_read (P : Submodule R M) : (read P).native = P := rfl

/-- Simplification removes assembly followed by reading, leaving the original tables. -/
@[simp] theorem read_native (D : DomainTables R M) : read D.native = D :=
  ext fun _ => Iff.rfl

/-- Theorem 22.2a(1) for one named submodule of the input tensor. -/
def equiv (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] :
    Submodule R M ≃ DomainTables R M :=
  ⟨read, native, native_read, read_native⟩

end DomainTables

end SHIGURE.Reconstruction
