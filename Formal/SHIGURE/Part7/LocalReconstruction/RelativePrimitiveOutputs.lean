import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveOutputRuleFamily
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeDecorationFields
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeOutputComparisons
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeCarrierFields

/-! # Primitive rule outputs over displayed carriers (Theorem 22.5)

## Implementation notes

Use the distinguished output sort of Part 3. Its type is the original
raw record type. All other sorts and rule parameters are named entries
with no category structure required. The independent component tests
include the two endpoint Laws, state preservation, and the extra predicate.
An actual change is read only after those tests. Its comparison with the
change reconstructed from the record follows from the raw round trip.
-/

noncomputable section

universe g u v w k hk l hl t ht a b j hj m hm n hn

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory ConstrainedChanges PrimitiveOutputRules Geometry SemanticChanges

namespace RuleFields

variable {G : Shape.{g}} {X : Type u} [Groupoid.{v} X] {aux : G.Aux → Type u}
  (p : Fields.{u,v,w} X) (O : Operations G X aux)

/-- Apply the component declarations at the distinguished output of Definition 8.1.
The remaining parameters and auxiliary data are named primitive choices. -/
def outputs : RuleFields.{g,u,v,w} O.rules where
  data
    | none => p.objects
    | some i => Rows.point (aux i)
  parameter r := Rows.point (O.Parameter r)
  comparison := p.arrows

/-- The output of the *local* rule is precisely the declared primitive family. -/
def outputTables : (outputs p O).Answer none ≃ p.objects.Data :=
  ⟨fun t => t.tables, fun t => ⟨t⟩, fun _ => rfl, fun _ => rfl⟩

/-- The local comparison instance at the distinguished option index. -/
local instance operationGroupoid : Groupoid.{w} ((outputs p O).Answer none) :=
  (outputs p O).answerGroupoid

/-- Any comparison of the chosen components, not just one on generated records,
is recovered from its questions at the assembled endpoints. -/
def comparisonTables (x y : (outputs p O).Answer none) :
    (x ⟶ y) ≃ (p.objects.assemble (outputTables p O x) ⟶
      p.objects.assemble (outputTables p O y)) :=
  (p.arrows _ _).assemble

/-- Inverting the membership test on the given names recovers all rejections too. -/
theorem output_iff (P : Set X) (allowed : ∀ i, Set (aux i)) (x : X) :
    (outputs p O).labels.data none x ∈
      ((outputs p O).labels.view (O.predicates P allowed)).predicates none ↔ x ∈ P :=
  ((outputs p O).membership (O.predicates P allowed) x).symm

end RuleFields

namespace Displayed

open PrimitiveRecords

variable {K : Type k} {L : Type l} {D : Type t}
  [Category.{hk} K] [Category.{hl} L] [Category.{ht} D]
  {U : K ⥤ D} {V : L ⥤ D}
  (A : Fields.{k,hk,a} K) (B : Fields.{l,hl,b} L)
  (state : ∀ x y : D, Rows.{ht,ht} (x ⟶ y))
  (J : Decorations.{_,_,_,_,_,_,j,hj} U V)

/-- Displayed endpoints, a directed state and the dependent witness comparisons.
The two levels of inverse equations refer to squares and witness transport. -/
def raw : Fields.{max k l ht j,max hk hl hj,max a b j hj} (PrimitiveRecords.Raw J) :=
  (Fields.comma A B state U V).core.decorated J

variable {G : Shape.{g}} {aux : G.Aux → Type (max k l ht j)}
  (O : Operations G (PrimitiveRecords.Raw J) aux) (P : Tests J) (allowed : ∀ i, Set (aux i))

/-- On any actual raw record, including one with failed Laws, the table criterion
is precisely the conjunction of the four independent tests in Part 3. -/
theorem admission (x : PrimitiveRecords.Raw J) :
    let d := RuleFields.outputs (raw A B state J) O
    d.labels.data none x ∈ (d.labels.view (O.predicates (Q P) allowed)).predicates none ↔
      P.srcLaw ((left J).obj x) ∧ P.tgtLaw ((right J).obj x) ∧ P.preserves x ∧ P.extra x :=
  (RuleFields.output_iff (raw A B state J) O (Q P) allowed x).trans (mem_iff P x)

variable {M : Type m} [Category.{hm} M] {N : Type n} [Category.{hn} N]

/-- The forgetful functor specified by the problem is sufficient for the fixed change
comparison, also for a carrier display in a coefficient mode. -/
theorem fixed (Φ : Adm P ⥤ ChangeGroupoid M) (e : M ≌ N)
    (edge : EndpointChoice) (x : ModelGroupoid M) :
    let d := RuleFields.outputs (raw A B state J) O
    let predicate := O.predicates (Q P) allowed
    (Expanded.fixed (d.admittedReading predicate) e.functor
      (d.forgetComparison predicate Φ e) edge x).IsEquivalence :=
  (RuleFields.outputs (raw A B state J) O).fixed_records (O.predicates (Q P) allowed) Φ e edge x

end Displayed

end SHIGURE.Reconstruction.Relative
