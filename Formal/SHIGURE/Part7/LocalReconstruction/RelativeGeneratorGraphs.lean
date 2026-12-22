import Formal.SHIGURE.Part7.LocalReconstruction.RelativeTypeGraphs

/-! # Reconstructing the generator transport of Definition 8.1

## Implementation notes

Query the parameter and data graphs before forming the types of transported
edges. The endpoints of each generator are the transported syntax trees.
At this stage only the images of edges are stored. The free action, descent
to the specified relations and action on inverses use the Chapter 8 API.
-/

noncomputable section

universe b h r u v e

namespace SHIGURE.Reconstruction.Relative.GeneratorGraphs

open CategoryTheory ConstrainedChanges Geometry

variable {S : RuleShape.{r}}

section Edge

variable {X Y : RuleData.{r,u} S}
  [Groupoid.{v} (X.Data S.outputType)] [Groupoid.{v} (Y.Data S.outputType)]
  (f : RuleMap X Y) (G : RuleComparisonGraph.{r,u,v,e} X) (G' : RuleComparisonGraph.{r,u,v,e} Y)

/-- A separate graph for each pair of closed candidates. -/
def edges : Rows (RuleComparisonMap f G G') :=
  (Rows.family fun x => Rows.family fun y =>
    Rows.graph (G.Edge x y) (G'.Edge (f.candidate x) (f.candidate y))).pack
    { toFun := fun g => ⟨fun {x y} => g x y⟩
      invFun := fun g x y => @g.onGenerator x y
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Each entry recovers the specified generator, before evaluation or quotient. -/
theorem edge_entry (t : (edges f G G').Data) {x y} (s : G.Edge x y) (s') :
    (t x y).graph () s s' ↔ ((edges f G G').assemble t).onGenerator s = s' :=
  FunctionGraph.mem_iff _ _ _

end Edge

variable {U : Type b} [Category.{h} U] {H : U → RuleData.{r,u} S}
  [∀ a : U, Groupoid.{v} ((H a).Data S.outputType)]
  (P : ∀ a, RulePresentation.{r,u,v,e} (H a))

/-- One pair of primitive graph systems for each actual arrow of the input. -/
def actions (H : U → RuleData.{r,u} S) : Rows (∀ (a b : U), (a ⟶ b) → RuleMap (H a) (H b)) :=
  Rows.family fun a => Rows.family fun b => Rows.family fun _ : a ⟶ b =>
    TypeGraphs.rows (H a) (H b)

/-- Only the preservation of the declared relations is checked at this step. -/
def generators (f : ∀ (a b : U), (a ⟶ b) → RuleMap (H a) (H b)) :
    Rows {g : ∀ (a b : U) (τ : a ⟶ b), RuleComparisonMap (f a b τ) (P a).graph (P b).graph //
      ∀ (a b : U) (τ : a ⟶ b), PreservesRuleRelations (P a) (P b) (g a b τ)} :=
  (Rows.family fun a => Rows.family fun b => Rows.family fun τ : a ⟶ b =>
    edges (f a b τ) (P a).graph (P b).graph).check fun g =>
      ∀ (a b : U) (τ : a ⟶ b), PreservesRuleRelations (P a) (P b) (g a b τ)

/-- The reconstructed action is the actual primitive action of Chapter 8. -/
def rows : Rows (RuleFamilyTransport P) :=
  ((actions H).next (generators P)).pack
    { toFun := fun t =>
        { raw := fun τ => t.1 _ _ τ
          generators := fun τ => t.2.val _ _ τ
          relations := fun τ => t.2.property _ _ τ }
      invFun := fun L => ⟨fun _ _ τ => L.raw τ,
        fun _ _ τ => L.generators τ, fun _ _ τ => L.relations τ⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable (t : (rows P).Data) {a b : U} (τ : a ⟶ b)

/-- The primitive action at each input arrow is assembled from its two graphs. -/
theorem raw_entry :
    ((rows P).assemble t).raw τ = (TypeGraphs.rows (H a) (H b)).assemble (t.1 a b τ) :=
  rfl

/-- Recover the generator action at this arrow and any two vertices. -/
theorem generator_entry {x y} (s : (P a).graph.Edge x y) (s') :
    (t.2.val a b τ x y).graph () s s' ↔ (((rows P).assemble t).generators τ).onGenerator s = s' :=
  edge_entry _ _ _ _ _ _

end SHIGURE.Reconstruction.Relative.GeneratorGraphs
