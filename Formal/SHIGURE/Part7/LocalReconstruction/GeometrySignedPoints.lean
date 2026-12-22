import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySignedCategory

/-! # Pointwise graph composition in the two directions of Example 22.2b

## Implementation notes

Queries for the ordinary directed map and the signed comparison have different
variance. For signed comparisons every raw bijection is indexed by a *target*
name. Reverse the raw bijection at that name, including its dependent data,
and keep it together with the return map on contexts. Coefficients still run
forward. Whole-family and configuration matching are derived graph
queries. Their truth is determined by all the corresponding point tests,
which may be infinite in number. Normalizing the inverse slots by transposing pairs then covers all
principal graphs by just two maps without inverting either context functor.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

open CategoryTheory

variable {L : Type u} {m : Mode} {glue : Bool}

namespace Renaming

variable {A B C : Names L}

/-- The entire dependent datum carries its own variable name. -/
def total (f : Renaming A B) : (Σ i, A.LocalData i) ≃ (Σ j, B.LocalData j) :=
  Equiv.sigmaCongr f.variableMap f.data

/-- On a named datum the total map is exactly the two forward entries. -/
theorem total_apply (f : Renaming A B) (i : A.Coord) (x : A.LocalData i) :
    f.total ⟨i, x⟩ = ⟨f.variableMap i, f.data i x⟩ := rfl

/-- Composite inverse queries on dependent data are computed in reverse order. -/
theorem total_comp (f : Renaming A B) (g : Renaming B C) (z : Σ k, C.LocalData k) :
    (f.comp g).total.symm z = f.total.symm (g.total.symm z) := by
  obtain ⟨⟨i, x⟩, rfl⟩ := (f.total.trans g.total).surjective z
  rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact (f.comp g).total.symm_apply_apply ⟨i, x⟩

end Renaming

/-- All forward carriers of a signed comparison. -/
inductive Forward (D : Declarations.{u,v} L) : Type (max u v)
  /-- A source point. -/
  | source (x : D.Source)
  /-- An Atom. -/
  | atom (x : D.Atom)
  /-- Any family, queried as a whole by its membership predicate. -/
  | family (p : D.Atom → Prop)
  /-- An arbitrary configuration, including both binary relations. -/
  | configuration (c : Configuration D.Atom)
  /-- A structure object. -/
  | object (x : D.Object)
  /-- An operation with its two endpoints. -/
  | operation (i j : D.Object) (x : D.Op i j)
  /-- A law index. -/
  | law (i : D.law.Index)
  /-- A law input. -/
  | input (i : D.law.Index) (x : D.law.Input i)
  /-- A term at a law. -/
  | term (i : D.law.Index) (x : D.law.Term i)
  /-- A result of term evaluation. -/
  | result (i : D.law.Index) (x : D.law.Result i)
  /-- A detector name. -/
  | detector (i : D.law.Index) (x : D.law.Detector i)
  /-- A functional quantity name. The value identification is only existential. -/
  | quantity (i : D.law.Quantity)
  /-- A predicate quantity name. -/
  | predicate (i : D.law.Predicate)
  /-- A signature axis. -/
  | signature (i : D.law.Axis)
  /-- A signature coordinate. -/
  | coordinate (i : D.law.Axis) (x : D.law.Coordinate i)
  /-- A context name. -/
  | context (i : D.Ctx)
  /-- A context arrow with its endpoints. -/
  | arrow (i j : D.Ctx) (x : D.Arrow i j)
  /-- An observable ring element. -/
  | observable (i : D.Ctx) (x : D.Obs i)
  /-- A coefficient. -/
  | coefficient (x : D.Coeff)
  /-- A point of a support. -/
  | support (i : D.Ctx) (x : D.real.Support i)
  /-- A realized axis. -/
  | axis (i : D.Ctx) (x : D.real.Axis i)
  /-- A realized observable. -/
  | realized (i : D.Ctx) (x : D.real.Observable i)

/-- Graph arguments on the return functor and its reindexed charts. -/
inductive Reverse (D : Declarations.{u,v} L) : Type u
  /-- A context name, including a name outside the forward image. -/
  | context (i : D.Ctx)
  /-- Both endpoints travel with the arrow. -/
  | arrow (i j : D.Ctx) (x : D.Arrow i j)
  /-- A variable at the chosen chart. -/
  | variableName (i : D.Ctx) (x : (D.chart i).Coord)
  /-- One variable and one of its local values. -/
  | datum (i : D.Ctx) (x : Σ k, (D.chart i).LocalData k)
  /-- A relation index at the chosen chart. -/
  | relation (i : D.Ctx) (x : (D.chart i).Relation)

namespace SignedMap

variable {X Y Z : Refined.{u,v} m glue L}

/-- Use the ring data of each reconstructed record. -/
local instance endpointRing (A : Refined.{u,v} m glue L) : CommRing A.basic.names.Coeff :=
  A.basic.data.ring

/-- Evaluate the forward point queries, including the coefficients. -/
def forward (a : SignedMap X Y) : Forward X.basic.names → Forward Y.basic.names
  | .source x => .source (a.base.source x)
  | .atom x => .atom (a.base.atom x)
  | .family p => .family (p ∘ a.base.atom.symm)
  | .configuration c => .configuration (c.transport a.base.atom)
  | .object i => .object (a.base.objects.obj i)
  | .operation i j x =>
      .operation (a.base.objects.obj i) (a.base.objects.obj j) (a.base.objects.map x)
  | .law i => .law (a.law.index i)
  | .input i x => .input (a.law.index i) (a.law.input i x)
  | .term i x => .term (a.law.index i) (a.law.term i x)
  | .result i x => .result (a.law.index i) (a.law.result i x)
  | .detector i x => .detector (a.law.index i) (a.law.detector i x)
  | .quantity i => .quantity (a.law.quantity i)
  | .predicate i => .predicate (a.law.predicate i)
  | .signature i => .signature (a.law.axis i)
  | .coordinate i x => .coordinate (a.law.axis i) (a.law.coordinate i x)
  | .context i => .context (a.context.arrows.obj i)
  | .arrow i j x =>
      .arrow (a.context.arrows.obj i) (a.context.arrows.obj j) (a.context.arrows.map x)
  | .observable i x => .observable (a.context.arrows.obj i) (a.context.observable i x)
  | .coefficient x => .coefficient (a.raw.coefficient x)
  | .support i x => .support (a.context.arrows.obj i) (m.apply (a.realization.support i) x)
  | .axis i x => .axis (a.context.arrows.obj i) (m.apply (a.realization.axis i) x)
  | .realized i x =>
      .realized (a.context.arrows.obj i) (m.apply (a.realization.observable i) x)

/-- Return the actual chart name and the inversely renamed entry. -/
def reverse (a : SignedMap X Y) : Reverse Y.basic.names → Reverse X.basic.names
  | .context i => .context (a.back.obj i)
  | .arrow i j x => .arrow (a.back.obj i) (a.back.obj j) (a.back.map x)
  | .variableName i x => .variableName (a.back.obj i) ((a.raw.atChart i).variableMap.symm x)
  | .datum i x => .datum (a.back.obj i) ((a.raw.atChart i).total.symm x)
  | .relation i x => .relation (a.back.obj i) ((a.raw.atChart i).relation.symm x)

/-- The forward identity fixes even the identifiers of dependent sorts. -/
theorem forward_identity (X : Refined.{u,v} m glue L) (x : Forward X.basic.names) :
    (identity X).forward x = x := by
  cases m <;> cases x <;> rfl

/-- There is no choice of intermediate name for a return identity. -/
theorem reverse_identity (X : Refined.{u,v} m glue L) (x : Reverse X.basic.names) :
    (identity X).reverse x = x := by
  cases m <;> cases x <;> rfl

/-- Every forward point of a composite uses the first image as intermediate point. -/
theorem forward_comp (a : SignedMap X Y) (b : SignedMap Y Z) (x : Forward X.basic.names) :
    (a.comp b).forward x = b.forward (a.forward x) := by
  cases x <;> try rfl
  all_goals cases m <;> rfl

/-- The final chart selects the intermediate chart even outside the forward image. -/
theorem reverse_comp (a : SignedMap X Y) (b : SignedMap Y Z) (x : Reverse Z.basic.names) :
    (a.comp b).reverse x = a.reverse (b.reverse x) := by
  cases x <;> try rfl
  all_goals
    simp only [reverse]
    rw [show (a.comp b).raw = ReturnChart.comp a.raw b.raw from rfl,
      ReturnChart.atChart_comp]
    first | rfl | rw [Renaming.total_comp]; rfl

end SignedMap

end SHIGURE.Reconstruction.Geometry
