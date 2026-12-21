import Formal.SHIGURE.Part7.LocalReconstruction.RelativePrimitiveOutputs
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeInvariantNames
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeBaseFields

/-! # The actual admissible records over theories (Equation 22.5)

## Implementation notes

Use the two native output declarations of Part 3. In the first one the
interpretation is fixed. In the second, the original written interpretation
is queried at each record. Comparisons keep equality in the theory category
without forcing equality of the written representatives. Both declarations
allow arbitrary decorations indexed by the actual primitive diagrams.
-/

noncomputable section

universe u g j hj a b

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory ConstrainedChanges PrimitiveOutputRules SemanticChanges

variable {S T : Theory.{u}} {G : Shape.{g}}

namespace FixedWords

open NativeRuleRecords

variable (i : Interpretation S T) (J : NativeDecorations.{u,j,hj} i)
  (extra : PrimitiveRecords.Raw J → Prop) {aux : G.Aux → Type (max (u + 1) j)}
  (O : Operations G (PrimitiveRecords.Raw J) aux) (allowed : ∀ r, Set (aux r))

/-- For a prescribed translation read every independent endpoint and state graph
and its transported decoration. -/
def declaration : RuleFields O.rules :=
  RuleFields.outputs ((Fields.nativeBase i).decorated J) O

/-- The assembled state passes exactly the two Law tests, the primitive checks
of this interpretation and the independent extra test of the record. -/
theorem accepted_iff (x : PrimitiveRecords.Raw J) :
    let d := declaration i J O
    d.labels.data none x ∈
      (d.labels.view (nativePredicates i J extra O allowed)).predicates none ↔
        S.Holds (rawChange i J x).X ∧ T.Holds (rawChange i J x).Y ∧
          (rawChange i J x).rawPrimitivePreserves ∧ extra x :=
  (RuleFields.output_iff ((Fields.nativeBase i).decorated J) O
    (PrimitiveRecords.Q (tests i J extra)) allowed x).trans
      (native_output_mem_iff i J extra O allowed x)

/-- The two real forgetful operations commute on the fixed change groupoids
without any assumed comparison of the records. -/
theorem fixed (p : EndpointChoice) (x : ModelGroupoid TotalModel.{u}) :
    let d := declaration i J O
    let q := nativePredicates i J extra O allowed
    let e := Cat.equivOfIso Translated.totalIso.{u}
    (Expanded.fixed (d.admittedReading q) e.functor
      (d.forgetComparison q (realChangeFunctorNative i J extra) e) p x).IsEquivalence :=
  (declaration i J O).fixed_records (nativePredicates i J extra O allowed)
    (realChangeFunctorNative i J extra) (Cat.equivOfIso Translated.totalIso) p x

end FixedWords

namespace VariableWords

open VariableNativeRecords

variable (J : Decorations.{u,j,hj} S T) (extra : VariableNativeRecords.Raw J → Prop)
  {aux : G.Aux → Type (max (u + 1) j)}
  (O : Operations G (VariableNativeRecords.Raw J) aux) (allowed : ∀ r, Set (aux r))

/-- All primitive answers for witnesses on individually chosen words and states. -/
def raw : Fields.{max (u + 1) j,max u hj,max u j hj} (VariableNativeRecords.Raw J) :=
  (Fields.variableBase S T).decorated J

/-- The actual chosen witness comparison is the answer at the identity probe.
In particular the same base square controls its target fiber. -/
theorem comparison {x y : VariableNativeRecords.Raw J} (t : ((raw J).arrows x y).Data) :
    witnessComparison J (((raw J).arrows x y).assemble t) =
      t.val.1.2.val.apply x.of.fiber (𝟙 _) :=
  (Fields.variableBase S T).witness_value J x y t

/-- Supply all three primitive formats to the typed rules with this output sort. -/
def declaration : RuleFields O.rules := RuleFields.outputs (raw J) O

/-- Both selected theories are checked on the reconstructed structures, and
the state is tested against this output's own representative. -/
theorem accepted_iff (x : VariableNativeRecords.Raw J) :
    let d := declaration J O
    d.labels.data none x ∈
      (d.labels.view (O.predicates (Q J extra) allowed)).predicates none ↔
        S.Holds ((left J).obj x) ∧ T.Holds ((right J).obj x) ∧
        (original J x).change.rawPrimitivePreserves ∧ extra x :=
  (RuleFields.output_iff (raw J) O (Q J extra) allowed x).trans (mem_iff J extra x)

/-- In a presentation allowing renaming, the two written Law tests and the
state equations transport along the unit. Only the extra predicate has to
be transported by its supplied comparison rule. -/
theorem renamed_iff {D : Type a} [Groupoid.{b} D]
    (E : VariableNativeRecords.Raw J ≌ D)
    (keep : ∀ {x y : VariableNativeRecords.Raw J}, (x ⟶ y) → extra x → extra y)
    (x : VariableNativeRecords.Raw J) :
    Q J extra x ↔
      ((Criteria.rule O.rules (O.predicates (Q J extra) allowed)).read E).objects.value
        (E.functor.obj x) :=
  Criteria.rule_iff (O.predicates (Q J extra) allowed) E
    (fun g => q_iff_of_comparison J extra keep g) x

/-- The fully faithful comparison from the actual rule and the comparison
with the actual change functor supply both choices of marked endpoint. -/
theorem fixed (p : EndpointChoice) (x : ModelGroupoid TotalModel.{u}) :
    let d := declaration J O
    let q := O.predicates (Q J extra) allowed
    let e := Cat.equivOfIso Translated.totalIso.{u}
    (Expanded.fixed (d.admittedReading q) e.functor
      (d.forgetComparison q (realChangeFunctor J extra) e) p x).IsEquivalence :=
  (declaration J O).fixed_records (O.predicates (Q J extra) allowed)
    (realChangeFunctor J extra) (Cat.equivOfIso Translated.totalIso) p x

end VariableWords

end SHIGURE.Reconstruction.Relative
