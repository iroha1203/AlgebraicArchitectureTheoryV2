import Formal.SHIGURE.Part7.LocalReconstruction.GeometryContextMaps
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryOverlapTransport
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryReadingReflection
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRefined
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryReturnCharts
import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySignedLaws
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryBaseMaps

/-! # Signed comparisons with a specified return of contexts (Example 22.2b)

## Implementation notes

For an equivalence of context categories the forward functor need not hit
every target name. Read the charts at all target names using the actual
backward graph. Observable and realization components are indexed by the
forward graph. Law indices and signature coordinates have two graph slots
each. The choices identifying invariant values will only enter a predicate.
This convention coexists with comparisons along a single directed functor.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

variable {m : Mode} {glue : Bool} {L : Type u}

/-- The principal maps, with no coherence, transport, or invertibility witnesses
other than the inverse graphs of the prescribed components. -/
structure SignedMap (X Y : Refined.{u,v} m glue L) where
  /-- The source, Atom and structure components. -/
  base : BaseMap X.basic.names.Source X.basic.names.Atom X.basic.names.Op
    Y.basic.names.Source Y.basic.names.Atom Y.basic.names.Op
  /-- Law and signature comparisons with both required bijections. -/
  law : SignedLaw X.basic.names.law Y.basic.names.law
  /-- The forward context graph and the observable-ring comparisons. -/
  context : ContextMap X.basic.data.context Y.basic.data.context
  /-- A second graph, with its own action on every target arrow. -/
  back : OnArrows Y.basic.names.Arrow X.basic.names.Arrow
  /-- The coefficient map and the charts at all target names. -/
  raw : letI := X.basic.data.ring
        letI := Y.basic.data.ring
        ReturnChart m back X.basic.names.chart Y.basic.names.chart
          X.basic.names.Coeff Y.basic.names.Coeff
  /-- The components at the source names, using the forward graph instead. -/
  realization : RealMap m context.arrows.obj X.basic.names.real Y.basic.names.real

namespace SignedMap

variable {X Y Z W : Refined.{u,v} m glue L}

/-- Read both context graphs before fixing the dependent local comparison slots. -/
def rows (X Y : Refined.{u,v} m glue L) : Rows (SignedMap X Y) := by
  letI := X.basic.data.ring
  letI := Y.basic.data.ring
  let first := (BaseMap.rows X.basic.names.Source X.basic.names.Atom X.basic.names.Op
    Y.basic.names.Source Y.basic.names.Atom Y.basic.names.Op).pair
    (SignedLaw.rows X.basic.names.law Y.basic.names.law)
  let forward := (ContextMap.rows X.basic.data.context Y.basic.data.context).next
    (V := fun c => RealMap m c.arrows.obj X.basic.names.real Y.basic.names.real)
    (fun c => RealMap.rows m c.arrows.obj X.basic.names.real Y.basic.names.real)
  let backward := (OnArrows.rows Y.basic.names.Arrow X.basic.names.Arrow).next
    (V := fun b => ReturnChart m b X.basic.names.chart Y.basic.names.chart
      X.basic.names.Coeff Y.basic.names.Coeff)
    (fun b => RawMap.rows m (OnArrows.identity Y.basic.names.Arrow)
      (X.basic.names.chart ∘ b.obj) Y.basic.names.chart X.basic.names.Coeff Y.basic.names.Coeff)
  exact (first.pair (forward.pair backward)).pack
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2.1.1, p.2.2.1, p.2.2.2, p.2.1.2⟩
      invFun := fun a => ((a.base, a.law), ⟨a.context, a.realization⟩, ⟨a.back, a.raw⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- All symbolic violations and residuals use the same exact equation correspondence. -/
def reading (a : SignedMap X Y) : X.basic.names.Reading → Y.basic.names.Reading
  | .symbolic i x => .symbolic (a.law.index i) (a.base.atom x)
  | .residual o i x => .residual (a.base.objects.obj o) (a.law.index i) (a.base.atom x)

/-- The support, axis, equation, witness and context roles keep their original indices. -/
def need (a : SignedMap X Y) : X.basic.names.Need → Y.basic.names.Need
  | .support x => .support (a.base.atom x)
  | .equation i x => .equation (a.law.index i) (a.base.atom x)
  | .witness i x => .witness (a.law.index i) (a.base.atom x)
  | .axis i => .axis (a.law.axis i)
  | .context i => .context (a.context.arrows.obj i)

/-- The two diagonal context graphs use the same name at every chart. -/
def identity (X : Refined.{u,v} m glue L) : SignedMap X X := by
  letI := X.basic.data.ring
  exact ⟨BaseMap.identity _ _ _, SignedLaw.identity _, ContextMap.identity _,
    OnArrows.identity _, RawMap.identity m _ _ _, RealMap.identity _ _⟩

/-- The forward graphs compose forwards, the two return graphs in the opposite order. -/
def comp (a : SignedMap X Y) (b : SignedMap Y Z) : SignedMap X Z := by
  letI := X.basic.data.ring
  letI := Y.basic.data.ring
  letI := Z.basic.data.ring
  exact ⟨a.base.comp b.base, a.law.comp b.law, a.context.comp b.context, b.back.comp a.back,
    ReturnChart.comp a.raw b.raw, a.realization.comp b.realization⟩

/-- The diagonal graphs give a left unit at every slot. -/
theorem id_comp (a : SignedMap X Y) : (identity X).comp a = a := by cases m <;> rfl

/-- The diagonal graphs give a right unit at every slot. -/
theorem comp_id (a : SignedMap X Y) : a.comp (identity Y) = a := by cases m <;> rfl

/-- The composite has the same return and forward graphs in either order of evaluation. -/
theorem assoc (a : SignedMap X Y) (b : SignedMap Y Z) (c : SignedMap Z W) :
    (a.comp b).comp c = a.comp (b.comp c) := by cases m <;> rfl

end SignedMap

end SHIGURE.Reconstruction.Geometry
