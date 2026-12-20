import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentDiscrete
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Descent

/-! # Locality of the allowed evaluation in §20.5

## Implementation notes

For the discrete values of (20.2), Definition 10.7 provides a bijection
between global values and compatible local values. Extract this bijection
from the actual restriction, so its forward function is the given one.
The descent theorem for conditional fibers then applies directly.
-/

universe b h v u w m k b' h' v' u' w' m' k'

noncomputable section

namespace SHIGURE.SolutionFamily

open CategoryTheory SHIGURE.ConstrainedChanges

variable {U : Type b} [Category.{h} U] {U' : Type b'} [Category.{h'} U']
  {R : Records.{b,h,v,u,w,m} U} {S : Records.{b',h',v',u',w',m'} U'}
  {A : Evaluation.{b,h,v,u,w,m,k} R} {B : Evaluation.{b',h',v',u',w',m',k'} S}
  {a : U} {b : U'}

namespace Restriction

/-- Construction 8.8 uses the existing inverses of all record comparisons. -/
local instance groupoid (a : U) : Groupoid (R.changes.obj ⟨a⟩) :=
  @Groupoid.ofIsGroupoid _ _ (R.groupoid a)

variable (d : Restriction A B a b)

/-- Definition 10.7 on the evaluation side, with the specified allowed sets. -/
abbrev LocalValues :=
  EvaluatedDescent.Local (Discrete.functor (fun x => Discrete.mk (d.values x)))
    (fun x => x.as ∈ A.allowed.obj a) (fun x => x.as ∈ B.allowed.obj b)

variable (k : d.LocalValues)

/-- The actual value restriction and its inverse on compatible local values. -/
def valueEquiv : A.values.obj a ≃ B.values.obj b :=
  letI := k.records
  Discrete.equivOfEquivalence
    (Discrete.functor (fun x => Discrete.mk (d.values x))).asEquivalence

/-- Locality supplies reflection as well as preservation of the value test. -/
theorem value_test (x : A.values.obj a) :
    x ∈ A.allowed.obj a ↔ d.valueEquiv k x ∈ B.allowed.obj b :=
  k.test ⟨x⟩

/-- In discrete values Definition 10.7 amounts to bijectivity on compatible
value records together with the two directions of the allowed-value test. -/
theorem localValues_iff :
    d.LocalValues ↔ Function.Bijective d.values ∧
      ∀ x, x ∈ A.allowed.obj a ↔ d.values x ∈ B.allowed.obj b := by
  constructor
  · intro H
    exact ⟨(d.valueEquiv H).bijective, d.value_test H⟩
  · rintro ⟨hf, ht⟩
    exact EvaluatedDescent.discrete_local (Equiv.ofBijective d.values hf)
      (A.allowed.obj a) (B.allowed.obj b) ht

variable [d.records.IsEquivalence] [d.models.Full] [d.models.Faithful]

include k in
/-- Theorem 10.8 applied to the primitive restriction of Construction 20.5.
Record descent and locality of the evaluation suffice, without a descent
assumption on solutions or on their marked records. -/
theorem effective : d.solutions.IsEquivalence :=
  EvaluatedDescent.discrete_equiv d.endpoint d.mark (d.valueEquiv k) (A.allowed.obj a)
    (B.allowed.obj b) (d.value_test k) d.square

/-- Equivalence of global solutions with the full category of compatible
local solutions. Its forward functor is restriction on the nose. -/
def gluing : A.family.obj ⟨a⟩ ≌ B.family.obj ⟨b⟩ :=
  letI := d.effective k
  d.solutions.asEquivalence

include k in
/-- Restriction on all comparisons has a unique inverse, even between
solutions with nontrivial automorphisms. -/
theorem comparisons (x y : A.family.obj ⟨a⟩) (f : d.solutions.obj x ⟶ d.solutions.obj y) :
    ∃! g : x ⟶ y, d.solutions.map g = f := by
  letI := d.effective k
  exact ⟨d.solutions.preimage f, d.solutions.map_preimage f,
    fun _ hg => d.solutions.map_injective (hg.trans (d.solutions.map_preimage f).symm)⟩

end Restriction

end SHIGURE.SolutionFamily
