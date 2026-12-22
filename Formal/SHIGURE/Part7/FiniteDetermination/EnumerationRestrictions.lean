import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationTables
import Mathlib.CategoryTheory.Groupoid

/-! # Admissibility, evaluation and witnesses in Theorem 23.2

## Implementation notes

The first groupoid will be the one computed from the primitive tables.
A second finite groupoid supplies the parameter and witness values and
their possible correspondences. These choices are enumerated independently
before running the given procedures. The conditions on comparisons are
only closure under the three operations of Definition 8.1.
-/

universe u v w r

namespace SHIGURE.FiniteDetermination.Search

open CategoryTheory Observation

/-- A primitive predicate with its specified terminating evaluator. -/
structure Procedure (A : Type u) where
  /-- Its independently specified meaning. -/
  condition : A → Prop
  /-- The test on a candidate, retaining the original finite tables as input. -/
  test : A → Bool
  /-- The two decisions agree on every candidate. -/
  correct : ∀ a, test a = true ↔ condition a

namespace Procedure

variable {A : Type u}

/-- Tag the test in the replayable report. -/
def scan (p : Procedure A) (tag : Check) : Scan p.condition :=
  Scan.test tag p.test p.correct

/-- An unconstrained field requires no computation on the value. -/
def free (A : Type u) : Procedure A := ⟨fun _ => True, fun _ => true, fun _ => by simp⟩

/-- A selected Boolean state has to be carried to the selected state. -/
def selected (a b : Bool) : Procedure (Bool → Bool) :=
  ⟨fun f => f a = b, fun f => decide (f a = b), fun _ => decide_eq_true_iff⟩

/-- Identity passes the witness test at a record compared to itself. -/
theorem selected_id (a : Bool) : ((selected a a).scan .witness).failures id = [] :=
  ((selected a a).scan .witness).correct id |>.mpr rfl

/-- Identity on these same states cannot exchange the two selected values. -/
theorem selected_mismatch :
    ((selected false true).scan .witness).failures id = [.witness] := rfl

/-- A different bijection does preserve the specified witness. -/
theorem selected_swap : ((selected false true).scan .witness).failures Bool.not = [] := rfl

end Procedure

/-- Separate object tests before a record can be used as an endpoint of a comparison. -/
structure ObjectTests (A : Type u) where
  /-- The primitive admissibility condition on tables. -/
  admissible : Procedure A
  /-- The requested value or evaluation condition. -/
  evaluation : Procedure A

namespace ObjectTests

variable {A : Type u} (d : ObjectTests A)

/-- Both independent tests are required. -/
def valid (a : A) : Prop := d.admissible.condition a ∧ d.evaluation.condition a

/-- Even when both conditions fail, both reasons are recorded. -/
def scan : Scan d.valid :=
  (d.admissible.scan .admissible).both (d.evaluation.scan .evaluation)

end ObjectTests

/-- Tests on the full record pair, including the chosen correspondence. -/
structure ComparisonTests (A : Type u) where
  /-- The comparison condition of the given groupoid. -/
  comparison : Procedure A
  /-- Compatibility with any declared parameters. -/
  parameter : Procedure A
  /-- Compatibility with every recorded witness. -/
  witness : Procedure A

namespace ComparisonTests

variable {A : Type u} (d : ComparisonTests A)

/-- Comparison admissibility does not imply parameter or witness compatibility. -/
def valid (a : A) : Prop :=
  d.comparison.condition a ∧ d.parameter.condition a ∧ d.witness.condition a

/-- All three tests are executed independently. -/
def scan : Scan d.valid :=
  (d.comparison.scan .comparison).both
    ((d.parameter.scan .parameter).both (d.witness.scan .witness))

end ComparisonTests

variable (A : Type u) [Groupoid.{v} A] (B : Type w) [Groupoid.{r} B]

/-- Admissibility on already generated primitive tables and freely varying
parameter/witness records. Comparisons may depend on both records, their
theory labels, the actual state maps and the chosen witness correspondence. -/
structure Restrictions where
  /-- Conditions for any two lists of input data joined into an object candidate. -/
  objects : ObjectTests (A × B)
  /-- Additional tests at every fixed ordered pair of such candidates. -/
  compare : ∀ x y : A × B, ComparisonTests ((x.1 ⟶ y.1) × (x.2 ⟶ y.2))
  /-- Identities are allowed at every valid record. -/
  refl : ∀ {x}, objects.valid x → (compare x x).valid (𝟙 _, 𝟙 _)
  /-- The specified parameter and witness operations preserve admissibility. -/
  trans : ∀ {x y z}, objects.valid x → objects.valid y → objects.valid z →
    ∀ f g, (compare x y).valid f → (compare y z).valid g →
      (compare x z).valid (f.1 ≫ g.1, f.2 ≫ g.2)
  /-- The prescribed inverse correspondence is allowed. -/
  symm : ∀ {x y}, objects.valid x → objects.valid y →
    ∀ f, (compare x y).valid f → (compare y x).valid (Groupoid.inv f.1, Groupoid.inv f.2)

namespace Restrictions

variable {A B} (D : Restrictions A B)

/-- Retain the two original components of every admissible record. -/
structure Record where
  /-- A primitive table together with its parameter and witness choices. -/
  data : A × B
  /-- Both input procedures accepted these values. -/
  valid : D.objects.valid data

/-- All accepted objects, via a product over the independent lists of choices. -/
def enumerate (a : Enumeration A) (b : Enumeration B) : Enumeration D.Record :=
  recode (D.objects.scan.solutions (product a b))
    { toFun := fun x => ⟨x.val,x.property⟩
      invFun := fun x => ⟨x.data,x.valid⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- On failure the serialized log rejects every choice of both components. -/
theorem missing_iff (a : Enumeration A) (b : Enumeration B) :
    D.objects.scan.replay (product a b) (D.objects.scan.log (product a b)) = true ↔
      IsEmpty D.Record := by
  rw [Scan.replay_log]
  exact ⟨fun h => ⟨fun x => h ⟨x.data,x.valid⟩⟩, fun h ⟨x,hx⟩ => h.false ⟨x,hx⟩⟩

/-- The full witness correspondence is part of a morphism. -/
abbrev Comparison (x y : D.Record) := {f // (D.compare x.data y.data).valid f}

/-- All three groupoid operations are computed componentwise before forgetting any evidence. -/
instance : Groupoid D.Record where
  Hom := D.Comparison
  id x := ⟨(𝟙 _, 𝟙 _), D.refl x.valid⟩
  comp {x y z} f g := ⟨(f.val.1 ≫ g.val.1, f.val.2 ≫ g.val.2),
    D.trans x.valid y.valid z.valid _ _ f.property g.property⟩
  inv {x y} f := ⟨(Groupoid.inv f.val.1, Groupoid.inv f.val.2),
    D.symm x.valid y.valid _ f.property⟩
  id_comp f := Subtype.ext (Prod.ext (Category.id_comp f.val.1) (Category.id_comp f.val.2))
  comp_id f := Subtype.ext (Prod.ext (Category.comp_id f.val.1) (Category.comp_id f.val.2))
  assoc f g h := Subtype.ext (Prod.ext (Category.assoc f.val.1 g.val.1 h.val.1)
    (Category.assoc f.val.2 g.val.2 h.val.2))
  inv_comp f := Subtype.ext (Prod.ext (Groupoid.inv_comp f.val.1) (Groupoid.inv_comp f.val.2))
  comp_inv f := Subtype.ext (Prod.ext (Groupoid.comp_inv f.val.1) (Groupoid.comp_inv f.val.2))

/-- All arrows retain their admissibility, parameters and witnesses. -/
def arrows (a : ∀ x y : A, Enumeration (x ⟶ y)) (b : ∀ x y : B, Enumeration (x ⟶ y))
    (x y : D.Record) : Enumeration (x ⟶ y) :=
  (D.compare x.data y.data).scan.solutions (product (a _ _) (b _ _))

/-- Project to the primitive table groupoid for endpoint and diagram evaluation. -/
def underlying : D.Record ⥤ A where
  obj x := x.data.1
  map f := f.val.1
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The witness projection shows that composition respects the actual correspondence operation. -/
def witnesses : D.Record ⥤ B where
  obj x := x.data.2
  map f := f.val.2
  map_id _ := rfl
  map_comp _ _ := rfl

end Restrictions

end SHIGURE.FiniteDetermination.Search
