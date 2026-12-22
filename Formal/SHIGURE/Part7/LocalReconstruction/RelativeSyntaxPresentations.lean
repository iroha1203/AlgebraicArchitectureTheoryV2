import Formal.SHIGURE.Part3.ConstrainedChanges.RuleTransport
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRows

/-! # Comparison generators and parallel word relations in Setting 22.4

## Implementation notes

For the typed rule data of Definition 8.1, ask for one generator type at each
ordered pair of closed output candidates. A second table gives the whole graph
of its interpretation in the groupoid of raw records. Using semantic arrows as
generator names would lose distinct generators with equal meanings.

Once the generators are known, the free groupoid supplies the indices for
the relation bits. Testing equality of evaluations instead would insert
unrequested relations and prevent the independent soundness test of
Proposition 8.2. The comparison queries therefore precede any restriction
to admissible records in the families of Construction 20.5.
-/

noncomputable section

universe r u v e

namespace SHIGURE.Reconstruction.Relative.SyntaxPresentations

open CategoryTheory ConstrainedChanges Geometry

variable {S : RuleShape.{r}} (H : RuleData.{r,u} S) [Groupoid.{v} (H.Data S.outputType)]

/-- The two dependent blocks of Definition 8.1(4) retain even empty generator
types and query their interpretations at every possible semantic arrow. -/
private def generators : Rows (RuleComparisonGraph.{r,u,v,e} H) :=
  let X := RuleCandidate H S.outputType
  let names := Rows.entries (fun _ : X × X => Type e)
  (names.next (V := fun E => ∀ p : X × X, E p → (p.1.eval ⟶ p.2.eval))
    (fun E => Rows.graphs E (fun p => p.1.eval ⟶ p.2.eval))).pack
    { toFun := fun t => ⟨fun x y => t.1 (x, y), fun {x y} => t.2 (x, y)⟩
      invFun := fun G => ⟨fun p => G.Edge p.1 p.2, fun _ => G.meaning⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The relation block of Definition 8.1(4) asks about every ordered pair
of parallel words before imposing the quotient equations. -/
private def relations (G : RuleComparisonGraph.{r,u,v,e} H) :
    Rows (HomRel (FreeRuleGroupoid G)) :=
  let W := FreeRuleGroupoid G
  (Rows.entries (fun _ : Σ x : W, Σ y : W, (x ⟶ y) × (x ⟶ y) => Prop)).pack
    { toFun := fun t x y f g => t ⟨x, y, f, g⟩
      invFun := fun R p => R p.2.2.1 p.2.2.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Setting 22.4 recovers the entire Part 3 presentation from the three
primitive tables, with an independent universe for comparison generators. -/
def rows : Rows (RulePresentation.{r,u,v,e} H) :=
  ((generators H).next (V := fun G => HomRel (FreeRuleGroupoid G)) (relations H)).pack
    { toFun := fun t => ⟨t.1, t.2⟩
      invFun := fun P => ⟨P.graph, P.relation⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The presentation round trip of Setting 22.4 preserves specified
relations even when they fail the test of Proposition 8.2. -/
theorem assemble_read (P : RulePresentation.{r,u,v,e} H) :
    (rows H).assemble ((rows H).assemble.symm P) = P :=
  (rows H).assemble.apply_symm_apply P

variable (t : (rows.{r,u,v,e} H).Data)

/-- The reverse round trip of Setting 22.4 restores all finite supports,
including negative generator graph and relation entries. -/
theorem read_assemble : (rows H).assemble.symm ((rows H).assemble t) = t :=
  (rows H).assemble.symm_apply_apply t

/-- Every occurrence of a candidate pair in Construction 22.1 gives the
same type of comparison generators, including their original names. -/
theorem edge_entry (F) (x y : RuleCandidate H S.outputType) (h) :
    t.1.1.entry F (x, y) h = ((rows H).assemble t).graph.Edge x y :=
  (t.1.1.value_eq F (x, y) h).symm

/-- The graph query of Setting 22.4 characterizes the actual comparison
assigned to a generator by Definition 8.1(4). -/
theorem meaning_entry {x y : RuleCandidate H S.outputType} (d : t.1.1.value (x, y))
    (a : x.eval ⟶ y.eval) :
    t.1.2.graph (x, y) d a ↔ ((rows H).assemble t).graph.meaning d = a :=
  t.1.2.graph_iff (x, y) d a

/-- The same comparison graph test works in every mixed finite support of
Construction 22.1, including supports with several candidate pairs. -/
theorem meaning_table_iff (F) {x y : RuleCandidate H S.outputType} (d : t.1.1.value (x, y))
    (a : x.eval ⟶ y.eval) (h) :
    t.1.2.tables.entry F ⟨(x, y), d, a⟩ h ↔ ((rows H).assemble t).graph.meaning d = a :=
  (iff_of_eq (t.1.2.tables.value_eq F ⟨(x, y), d, a⟩ h).symm).trans (meaning_entry H t d a)

/-- Proposition 8.2 on a one-edge word. The free groupoid lift uses the
unique semantic comparison named in the generator table. -/
theorem freeEvaluation_generator
    {x y : RuleVertex ((rows H).assemble t).graph} (d : x ⟶ y) :
    ((rows H).assemble t).graph.freeEvaluation.map ((Quiver.FreeGroupoid.of _).map d) =
      t.1.2.apply (x.candidate, y.candidate) d :=
  free_lift_map_generator ((rows H).assemble t).graph.prefunctor d

/-- The singleton answer in Setting 22.4 detects exactly the designated
relation, before closing it under composition or inversion. -/
theorem relation_entry {x y : FreeRuleGroupoid ((rows H).assemble t).graph} (f g : x ⟶ y) :
    t.2.value ⟨x, y, f, g⟩ ↔ ((rows H).assemble t).relation f g :=
  Iff.rfl

/-- A parallel word pair has the same answer in every finite table of
Construction 22.1 in which it occurs. -/
theorem relation_table_iff (F) {x y : FreeRuleGroupoid ((rows H).assemble t).graph}
    (f g : x ⟶ y) (h) :
    t.2.entry F ⟨x, y, f, g⟩ h ↔ ((rows H).assemble t).relation f g :=
  (iff_of_eq (t.2.value_eq F ⟨x, y, f, g⟩ h).symm).trans (relation_entry H t f g)

/-- The hypothesis on relations in Proposition 8.2 is equivalent to the
evaluation test at every positive relation entry of Setting 22.4. -/
theorem relationsSound_iff :
    RelationsSound ((rows H).assemble t) ↔
      ∀ (x y : FreeRuleGroupoid ((rows H).assemble t).graph) (f g : x ⟶ y) F h,
        t.2.entry F ⟨x, y, f, g⟩ h →
          ((rows H).assemble t).graph.freeEvaluation.map f =
            ((rows H).assemble t).graph.freeEvaluation.map g := by
  constructor
  · intro sound x y f g F h bit
    exact sound x y f g ((relation_table_iff H t F f g h).mp bit)
  · intro test x y f g related
    exact test x y f g _ (Finset.mem_singleton_self _) ((relation_entry H t f g).mpr related)

end SHIGURE.Reconstruction.Relative.SyntaxPresentations
