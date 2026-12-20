import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Validity
import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Rules

/-! # Typed rule expressions on all completions

Section 20.3. A candidate may determine an entire record or only one
of its entries. The remaining entries, marks and allowed values belong
to the solution, never to the data of the candidate test.

## Implementation notes

Parameter types may vary with the coefficient object. We use Chapter 8's
primitive action on parameters and rule interpretations. Its syntactic
induction supplies the equality after transport. In the case of a whole
record we need only the defining square on raw record objects. In
particular there is no assumption about tests on solutions, and arrows
of the joint base need not be invertible.
-/

universe b h v u w m k r s

noncomputable section
namespace SHIGURE.SolutionFamily

open CategoryTheory ConstrainedChanges

variable {U : Type b} [Category.{h} U] {S : RuleShape.{r}}
  {H : U → RuleData.{r,u} S}

section Entry

variable {R : Records.{b,h,v,s,w,m} U}
  {d : S.TypeName} (read : ∀ i, R.Marked i → (H i).Data d)

/-- A proposed expression fixes the indicated part of the raw record. -/
def Matches (i : U) (e : RuleCandidate (H i) d) (x : R.Marked i) : Prop :=
  read i x = e.eval

/-- The test is exactly the original bottom-up evaluation relation. -/
theorem matches_iff (i : U) (e : RuleCandidate (H i) d) (x : R.Marked i) :
    Matches read i e x ↔ RuleEvaluates e.val (read i x) :=
  eq_comm.trans (e.eval_eq_iff _)

/-- Transport any typed entry using the specified action on raw data.
The expression itself is transported recursively on all parameter leaves. -/
theorem matches_map {i j : U} (τ : i ⟶ j) (f : RuleMap (H i) (H j))
    (entry : ∀ x, read j ((R.carry τ).obj x) = f.onData d (read i x))
    (e : RuleCandidate (H i) d) (x : R.Marked i) (hx : Matches read i e x) :
    Matches read j (f.candidate e) ((R.carry τ).obj x) :=
  (entry x).trans ((congrArg (f.onData d) hx).trans (f.eval_candidate e).symm)

/-- A candidate may leave all other entries of the record open. -/
theorem entry_valid_map (A : Evaluation.{b,h,v,s,w,m,k} R)
    {i j : U} (τ : i ⟶ j) (f : RuleMap (H i) (H j))
    (entry : ∀ x, read j ((R.carry τ).obj x) = f.onData d (read i x))
    (e : RuleCandidate (H i) d) :
    A.Valid (Matches read) i e → A.Valid (Matches read) j (f.candidate e) :=
  A.valid_map τ (matches_map read τ f entry e)

end Entry

variable [∀ i : U, Groupoid.{v} ((H i).Data S.outputType)]
  {Q : ∀ i, AdmissibleData (H i)} (T : RuleRecordTransport Q)
  {M : Pseudofunctor (LocallyDiscrete U) Cat.{w,m}}
  (P : FamilyComparison (semanticRuleFamily T) M)
  (a : FamilyComparison (terminalGroupoidFamily (B := U)) M)

/-- Reading the whole raw record forgets the endpoint mark. -/
def record (i : U) (x : (fromCoefficientRule T P a).Marked i) :
    (H i).Data S.outputType := x.fst.obj

variable (A : Evaluation.{b,h,v,u,w,m,k} (fromCoefficientRule T P a))
  {i j : U} (τ : i ⟶ j) (f : RuleMap (H i) (H j))
  (objects : ∀ c, (T.map τ).obj c = f.onData S.outputType c)
  (e : RuleCandidate (H i) S.outputType)

/-- The semantic action is the actual record functor of Definition 8.1. -/
theorem record_carry (x : (fromCoefficientRule T P a).Marked i) :
    record T P a j (((fromCoefficientRule T P a).carry τ).obj x) =
      (T.map τ).obj x.fst.obj := rfl

include objects in
/-- For the raw record, the required test transport is a consequence
of the primitive object square and the evaluation induction. -/
theorem matches_record (x : (fromCoefficientRule T P a).Marked i)
    (hx : Matches (record T P a) i e x) :
    Matches (record T P a) j (f.candidate e)
      (((fromCoefficientRule T P a).carry τ).obj x) :=
  matches_map (record T P a) τ f (fun y => objects y.fst.obj) e x hx

/-- Section 20.3. Transport every completed solution, including its
unspecified identification and allowed value, over any coefficient arrow. -/
def candidateCompletion
    (x : A.Completions (Matches (record T P a)) i e) :
    A.Completions (Matches (record T P a)) j (f.candidate e) :=
  A.mapCompletion τ (matches_record T P a τ f objects e) x

/-- This action on completions is exactly the conditional family map. -/
theorem candidateCompletion_val
    (x : A.Completions (Matches (record T P a)) i e) :
    (candidateCompletion T P a A τ f objects e x).val =
      (A.family.map τ.toLoc).toFunctor.obj x.val := rfl

include objects in
/-- Section 20.3. Validity of the actual typed candidate is preserved.
No solution or comparison in the target is supplied in advance. -/
theorem candidate_valid_map :
    A.Valid (Matches (record T P a)) i e →
      A.Valid (Matches (record T P a)) j (f.candidate e) :=
  A.valid_map τ (matches_record T P a τ f objects e)

end SHIGURE.SolutionFamily
