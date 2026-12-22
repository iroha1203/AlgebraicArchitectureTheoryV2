import Formal.SHIGURE.Part7.LocalReconstruction.RelativeMarkGraphs

/-! # Independent evaluation entries over the joint base in Setting 22.4

## Implementation notes

The value carriers and each of the three families of entries are specified
before testing a functor law. The value transport is given at each point,
including disallowed values. The mark argument is the actual pair of
arrows with two inverse equations. Only this argument is moved in the
transport test, so the test does not refer to a previously supplied
evaluation or a category of solutions.
-/

noncomputable section

universe b h v u w m k

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory CategoryTheory.Pseudofunctor ConstrainedChanges SolutionFamily

variable {U : Type b} [Category.{h} U]

/-- Raw outputs of the three graphs, for prescribed carriers E. -/
structure ValueFields (R : Records.{b,h,v,u,w,m} U) (E : U → Type k) where
  /-- Pointwise action of each input arrow. -/
  act : ∀ {a b : U}, (a ⟶ b) → E a → E b
  /-- Permission at each value of each carrier. -/
  allow : ∀ a, E a → Prop
  /-- Read every marked candidate, independently of permission. -/
  value : ∀ a (c : R.changes.obj ⟨a⟩),
    Changes.Identification ((R.endpoint.app a).obj c) (R.input a) → E a

namespace ValueFields

variable {R : Records.{b,h,v,u,w,m} U} {E : U → Type k}

/-- The transported argument of equation (20.2a), as a pair of graphs. -/
def carry (R : Records.{b,h,v,u,w,m} U) {a b : U} (τ : a ⟶ b)
    (c : R.changes.obj ⟨a⟩)
    (p : Changes.Identification ((R.endpoint.app a).obj c) (R.input a)) :
    Changes.Identification ((R.endpoint.app b).obj
      ((R.changes.map τ.toLoc).toFunctor.obj c)) (R.input b) :=
  Changes.identification _ _ (R.carryIso τ c ((Changes.identification _ _).symm p))

/-- These tests use no final solution membership or comparison functor. -/
structure Valid (d : ValueFields R E) : Prop where
  /-- Diagonal on all values. -/
  unit : ∀ a (x : E a), d.act (𝟙 a) x = x
  /-- The two successive lookups give the composite lookup. -/
  comp : ∀ {a b c : U} (τ : a ⟶ b) (σ : b ⟶ c) (x : E a),
    d.act (τ ≫ σ) x = d.act σ (d.act τ x)
  /-- Only the forward condition on membership is required. -/
  preserve : ∀ {a b : U} (τ : a ⟶ b) {x : E a}, d.allow a x → d.allow b (d.act τ x)
  /-- The fixed-input test includes the entire identification. -/
  invariant : ∀ a {c e : R.changes.obj ⟨a⟩} (γ : c ⟶ e)
    (p : Changes.Identification ((R.endpoint.app a).obj c) (R.input a))
    (q : Changes.Identification ((R.endpoint.app a).obj e) (R.input a)),
    (R.endpoint.app a).map γ ≫ q.val.1 = p.val.1 → d.value a c p = d.value a e q
  /-- Equation (20.2a) before imposing permission. -/
  transport : ∀ {a b : U} (τ : a ⟶ b) (c : R.changes.obj ⟨a⟩)
    (p : Changes.Identification ((R.endpoint.app a).obj c) (R.input a)),
    d.value b ((R.changes.map τ.toLoc).toFunctor.obj c) (carry R τ c p) =
      d.act τ (d.value a c p)

variable (d : ValueFields R E)

/-- Reconstruct E without requiring invertibility of any value map. -/
def values (hd : d.Valid) : U ⥤ Type k where
  obj := E
  map τ := ↾d.act τ
  map_id a := by ext x : 1; exact hd.unit a x
  map_comp τ σ := by ext x : 1; exact hd.comp τ σ x

/-- Assemble both the allowed subfunctor and the evaluation of each marked record. -/
def assemble (hd : d.Valid) : Evaluation R where
  values := d.values hd
  allowed := { obj := d.allow, map := fun {_ _} τ {_} h => hd.preserve τ h }
  read a c α := d.value a c (Changes.identification _ _ α)
  invariant a {_ _} γ α β := hd.invariant a γ (Changes.identification _ _ α)
    (Changes.identification _ _ β)
  natural τ c α := hd.transport τ c (Changes.identification _ _ α)

/-- The full value action is recovered at the given point. -/
theorem values_map (hd : d.Valid) {a b : U} (τ : a ⟶ b) (x : E a) :
    (d.assemble hd).values.map τ x = d.act τ x := rfl

/-- Permission is tested on the original value. -/
theorem allowed_iff (hd : d.Valid) (a : U) (x : E a) :
    x ∈ (d.assemble hd).allowed.obj a ↔ d.allow a x := Iff.rfl

/-- Evaluation reads the original entry at the precise mark. -/
theorem read_mark (hd : d.Valid) (a : U) (c : R.changes.obj ⟨a⟩)
    (p : Changes.Identification ((R.endpoint.app a).obj c) (R.input a)) :
    (d.assemble hd).read a c ((Changes.identification _ _).symm p) = d.value a c p := rfl

variable (A : Evaluation.{b,h,v,u,w,m,k} R)

/-- Extract point values, permissions, and readings of all marked records. -/
def read : ValueFields R A.values.obj where
  act τ x := A.values.map τ x
  allow := A.allowed.obj
  value a c p := A.read a c ((Changes.identification _ _).symm p)

/-- Functoriality, preservation, invariance and (20.2a) imply the tests. -/
theorem valid_read : (read A).Valid where
  unit _ x := FunctorToTypes.map_id_apply A.values x
  comp τ σ x := FunctorToTypes.map_comp_apply A.values τ σ x
  preserve {_ _} τ {_} h := A.allowed.map τ h
  invariant a {_ _} γ p q := A.invariant a γ ((Changes.identification _ _).symm p)
    ((Changes.identification _ _).symm q)
  transport τ c p := A.natural τ c ((Changes.identification _ _).symm p)

/-- Every marked value and transport, including the restriction to V, is recovered. -/
theorem assemble_read : (read A).assemble (valid_read A) = A := by
  cases A
  rfl

/-- An accepted family of point values survives the round trip exactly. -/
theorem read_assemble (hd : d.Valid) :
    (⟨(d.assemble hd).values.obj, read (d.assemble hd), valid_read _⟩ :
      Σ M : U → Type k, {e : ValueFields R M // e.Valid}) = ⟨E, d, hd⟩ := by
  cases d
  rfl

/-- Evaluation data and independently tested entries have inverse readings. -/
def equivalence (R : Records.{b,h,v,u,w,m} U) :
    (Σ M : U → Type k, {e : ValueFields R M // e.Valid}) ≃ Evaluation R where
  toFun p := p.2.val.assemble p.2.property
  invFun A := ⟨A.values.obj, read A, valid_read A⟩
  left_inv p := read_assemble p.2.val p.2.property
  right_inv := assemble_read

universe i j l n

/-- At a local model the abstract argument in the transport test is precisely
the mark computed from the three original graph pairs. -/
theorem carry_local (P : Presentation.{b,h,v,u,w,m,i,j,l,n} R) {a b : U}
    (τ : a ⟶ b) (x : P.records a)
    (p : Changes.Identification ((P.localRecords.endpoint.app a).obj x) (P.localRecords.input a)) :
    carry P.localRecords τ x p = P.moveMark τ x p := rfl

end ValueFields

end SHIGURE.Reconstruction.Relative
