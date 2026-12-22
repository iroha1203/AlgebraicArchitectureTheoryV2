import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySignedMaps
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryGenerationMaps
import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySensorMaps

/-! # All tests on signed comparisons (Example 22.2b)

## Implementation notes

The two primitive coverage tests concern every requirement and visibility
entry. In the version retaining particular diagrams we also compare each
specified family of arrows. This extra test is separate because a diagram
whose intersection names are fixed may fail to remain specified when its
images are replaced by isomorphic names. The test on the overlap operation
itself compares the two names up to isomorphism in both versions.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry.SignedMap

variable {m : Mode} {glue diagrams : Bool} {L : Type u} {X Y Z : Refined.{u,v} m glue L}

/-- The primitive tests on the signed graphs. The two returns are checked through
identity and composition of actual context arrows. -/
structure Valid (a : SignedMap X Y) (diagrams : Bool) : Prop where
  /-- Directed source, Atom and structure equations. -/
  base : a.base.Preserves X.basic.data.base X.basic.data.operations
    Y.basic.data.base Y.basic.data.operations
  /-- Exact extraction and exact generation at each finite family. -/
  generation : a.base.Reflects X.basic.data.base X.basic.data.operations
    Y.basic.data.base Y.basic.data.operations
  /-- The law values, functional invariant existence, and all forward tests. -/
  law : a.law.toLaw.Preserves a.base.objects.obj X.basic.data.equations X.basic.data.quantities
    Y.basic.data.equations Y.basic.data.quantities
  /-- Both predicate invariants and signature selection are reflected. -/
  reflected : a.law.toLaw.Reflects a.base.objects.obj X.basic.data.quantities Y.basic.data.quantities
  /-- Structural transport of every detector and annotation. -/
  sensors : X.basic.data.sensors.Preserves Y.basic.data.sensors a.base.atom a.law.toLaw
  /-- The forward functor, observable rings and all readouts commute. -/
  context : a.context.Preserves a.reading
  /-- Both operations are respected on the backward graph. -/
  back : a.back.Preserves Y.basic.data.context.compose X.basic.data.context.compose
  /-- Return comparison on source objects and arrows. -/
  left : (a.context.arrows.comp a.back).Undo X.basic.data.context.compose
  /-- Return comparison on target objects and arrows. -/
  right : (a.back.comp a.context.arrows).Undo Y.basic.data.context.compose
  /-- Every required reading is preserved with its root. -/
  required : ∀ i x, X.basic.data.coverage.required i x →
    Y.basic.data.coverage.required (a.context.arrows.obj i) (a.need x)
  /-- Visibility, including on a mixed overlap, is transported. -/
  visible : ∀ i x, X.basic.data.coverage.visible i x →
    Y.basic.data.coverage.visible (a.context.arrows.obj i) (a.need x)
  /-- The optional preservation test for named diagrams, with all their arrows. -/
  chosen : diagrams = true → ∀ d, X.basic.data.coverage.chosen d →
    Y.basic.data.coverage.chosen (d.map a.context.arrows)
  /-- The overlap comparison at all target triples. -/
  overlap : Overlap.Transport X.rule Y.rule a.context.arrows a.back Y.basic.data.context.compose
  /-- Exact equality or explicit chart correspondence over the backward functor. -/
  raw : letI := X.basic.data.ring
        letI := Y.basic.data.ring
        a.raw.Preserves (X.basic.data.raw.reindex a.back) Y.basic.data.raw
  /-- Forward readings and the three naturality squares. -/
  realization : RealMap.Preserves (f := a.context.arrows) a.realization
    X.basic.data.realization Y.basic.data.realization a.base.atom
  /-- In the explicit case the three readings are also reflected. -/
  readings : RealMap.Exact (f := a.context.arrows) a.realization
    X.basic.data.realization Y.basic.data.realization a.base.atom

/-- Both coherent composites are obtained from this comparison's own graphs. -/
theorem Valid.returns {a : SignedMap X Y} (h : a.Valid diagrams) :
    a.context.arrows.Returns a.back X.basic.data.context.compose Y.basic.data.context.compose :=
  ⟨h.context.functor, h.back, h.left, h.right⟩

/-- In the named version all the original coverage tests hold simultaneously. -/
theorem Valid.coverage {a : SignedMap X Y} (h : a.Valid true) :
    X.basic.data.coverage.Preserves Y.basic.data.coverage a.context.arrows a.need :=
  ⟨h.required, h.visible, h.chosen rfl⟩

/-- Every object admits its diagonal comparison in both diagram conventions. -/
theorem valid_id (X : Refined.{u,v} m glue L) (diagrams : Bool) :
    (identity X).Valid diagrams := by
  letI := X.basic.data.ring
  have h := OnArrows.returns_id X.basic.valid.context.category
  have e : (identity X).need = id := by funext x; cases x <;> rfl
  refine ⟨BaseMap.preserves_id _ _, BaseMap.reflects_id _ _, LawMap.preserves_id _ _,
    LawMap.reflects_id _, Sensors.preserves_id _, ?_, h.reverse, h.left, h.right, ?_, ?_,
    fun _ _ => id, Overlap.transport_id X.rule X.basic.valid.context.category,
    RawMap.preserves_id m X.basic.data.raw, RealMap.preserves_id m _, RealMap.exact_id m _⟩
  · rw [show (identity X).reading = id by funext x; cases x <;> rfl]
    exact ContextMap.preserves_id _
  · rw [e]
    exact fun _ _ => id
  · rw [e]
    exact fun _ _ => id

/-- Composition uses exactly the same intermediate forward and return graphs in all
conditions, including the reindexing of a raw comparison before coefficient change. -/
theorem Valid.comp {a : SignedMap X Y} {b : SignedMap Y Z} (h : a.Valid diagrams)
    (k : b.Valid diagrams) : (a.comp b).Valid diagrams := by
  letI := X.basic.data.ring
  letI := Y.basic.data.ring
  letI := Z.basic.data.ring
  have p := h.returns.comp k.returns X.basic.valid.context.category
    Y.basic.valid.context.category Z.basic.valid.context.category
  have e : (a.comp b).need = b.need ∘ a.need := by funext x; cases x <;> rfl
  refine ⟨h.base.comp k.base, h.generation.comp k.generation, h.law.comp k.law,
    h.reflected.comp k.reflected, h.sensors.comp k.sensors, ?_, p.reverse, p.left, p.right, ?_,
    ?_, fun r d hd => k.chosen r _ (h.chosen r d hd),
    h.overlap.comp k.overlap k.context.functor Z.basic.valid.context.category,
    ReturnChart.preserves_comp h.raw k.raw,
    h.realization.comp k.realization, h.readings.comp k.readings⟩
  · rw [show (a.comp b).reading = b.reading ∘ a.reading by funext x; cases x <;> rfl]
    exact h.context.comp k.context
  · rw [e]
    exact fun i x hx => k.required _ _ (h.required i x hx)
  · rw [e]
    exact fun i x hx => k.visible _ _ (h.visible i x hx)

/-- The actual selected architecture object commutes with each such comparison. -/
theorem Valid.selected {a : SignedMap X Y} (h : a.Valid diagrams) :
    a.base.objects.obj X.basic.selected = Y.basic.selected :=
  h.base.generated_selected h.generation X.basic.valid.base Y.basic.valid.base

end SHIGURE.Reconstruction.Geometry.SignedMap
