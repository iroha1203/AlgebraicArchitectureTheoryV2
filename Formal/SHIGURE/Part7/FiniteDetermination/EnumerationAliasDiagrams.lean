import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationAliasAmbient

/-! # Renamed diagram completions with selected witnesses (Theorem 23.2)

## Implementation notes

Use the actual functor on the presented shape and a natural isomorphism
on the independently given fixed shape. Equality on state maps alone could
accept a forbidden type component, so the fixed vertices still carry the
input type test. On an arbitrary input functor the source of a component
is identified with the listed vertex by the generator readback equation.
Heterogeneous equality expresses literal equality of the two theory arrows
across that identification. Every comparison retains its global theory tuple and
its witness correspondence. The comparison in Definition 8.11 computes
composition on the whole diagram, including paths of arbitrary length.
-/

universe u v w r s t z k l b c m n

namespace SHIGURE.FiniteDetermination.Search.Alias.Carriers

open CategoryTheory Observation Labeling Presentation ConstrainedChanges

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}
variable {P : Type r} [Groupoid.{s} P] {V : Type t} [Quiver.{z} V]
variable {W : Type k} [Quiver.{l} W]
variable {D : Diagram L P V} {R : HomRel (Paths V)} {K : HomRel (Paths W)}
variable {ι : Shape K ⥤ Shape R}
variable (e d : Carriers L) (F : D.Fixed ι)

/-- A native completion on the alternate carriers. The choice of allowed type at
each fixed vertex is tested against the original input for the ambient type. -/
noncomputable abbrev Completion :=
  Σ X : (e.diagrams D).Native R,
    Σ g : ∀ a : W, {g : (D.index (atVertex ι a)).obj X.1.tag ⟶ (F.values.node a).index //
        F.accept X.1.tag a g = true},
    {α : ι ⋙ X.2.val ≅ d.fixedDiagram F //
      ∀ a, HEq (α.app (vertex K a)).hom.base (L.theoryIso (g a).val).hom}

/-- Conjugating a fixed identification at each vertex preserves its underlying
theory comparison, in addition to preserving naturality on all fixed arrows. -/
theorem fixed_base (x : D.Solution R) (α : ι ⋙ x.diagram ≅ F.diagram) (a : W) :
    ((((Functor.isoWhiskerLeft ι (e.ambientIso x)).isoCongr (d.fixedIso F) α).app
      (vertex K a)).hom.base) = (α.app (vertex K a)).hom.base :=
  e.base d (x.node (atVertex ι a)) (F.values.node a) (α.app (vertex K a)).hom

/-- Transport a dependent pair via its two forward maps. Keeping this formula
explicit avoids reducing the inverse identifications of large functor types. -/
private def transfer {A B : Type*} {U : A → Type*} {V : B → Type*}
    (f : A ≃ B) (g : ∀ a, U a ≃ V (f a)) : (Σ a, U a) ≃ (Σ b, V b) where
  toFun p := ⟨f p.1, g p.1 p.2⟩
  invFun := (Equiv.sigmaCongr f g).symm
  left_inv p := (Equiv.sigmaCongr f g).symm_apply_apply p
  right_inv p := (Equiv.sigmaCongr f g).apply_symm_apply p

/-- Theorem 23.2 for the fixed diagram before the independent parameter tests.
The inverse applies to arbitrary native functors and their allowed fixed identifications. -/
noncomputable def completionEquiv : F.Solution ≃ e.Completion d F :=
  F.nativeEquiv.trans (transfer (e.ambient D R) fun x =>
    transfer (Equiv.refl _) fun _ =>
      Equiv.subtypeEquiv ((Functor.isoWhiskerLeft ι (e.ambientIso x)).isoCongr (d.fixedIso F))
        fun α => forall_congr' fun a =>
          ⟨fun h => heq_of_eq ((e.fixed_base d F x α a).trans h),
            fun h => (e.fixed_base d F x α a).symm.trans (eq_of_heq h)⟩)

variable {F} (x y : F.Solution)

/-- The actual completion in Definition 8.11 obtained by moving the ambient
diagram, the fixed diagram and the entire natural identification together. -/
noncomputable def movedCompletion : DiagramCompletion ι (d.fixedDiagram F) :=
  Alias.completion (d.fixedIso F) x.obj (e.ambientIso x.raw.ambient)

/-- The forward map on a native point projects to the given ambient solution. -/
private theorem native_index : (F.nativeEquiv x).1 = x.raw.ambient := rfl

/-- Native identification is read back without changing a component. -/
private theorem native_identification :
    (F.nativeEquiv x).2.2.val = fixedIdentification ι F.diagram x.obj := rfl

/-- The semantic two-fiber transport and the object equivalence induce the same
renamed functor on every arrow of the presented ambient category. -/
theorem moved_completion_diagram :
    (e.movedCompletion d x).fst.of = (e.completionEquiv d F x).1.2.val :=
  congrArg (fun a => (e.ambient D R a).2.val) (native_index x).symm

/-- The two transports also agree on the entire chosen natural identification. -/
theorem moved_completion_identification :
    fixedIdentification ι (d.fixedDiagram F) (e.movedCompletion d x) =
      (e.completionEquiv d F x).2.2.val := by
  apply (Alias.completion_identification (d.fixedIso F) x.obj (e.ambientIso x.raw.ambient)).trans
  exact congrArg ((Functor.isoWhiskerLeft ι (e.ambientIso x.raw.ambient)).isoCongr
    (d.fixedIso F)) (native_identification x).symm

/-- All actual comparisons over the permitted theory tuples. The fixed equation
is imposed in Definition 8.11, hence on both the theory and state components. -/
noncomputable abbrev CompletionSquare :=
  Σ g : x.raw.ambient.raw.tag ⟶ y.raw.ambient.raw.tag,
    {f : e.movedCompletion d x ⟶ e.movedCompletion d y //
      ∀ a : V, (f.fst.iso.app (vertex R a)).hom.base = (L.theoryIso ((D.index a).map g)).hom}

/-- The actual type of each vertex comparison is unchanged by the two vertex
renamings. This applies also to comparisons between distinct ambient types. -/
theorem comparison_base (f : x.obj ⟶ y.obj) (a : V) :
    (((Alias.completionHom (d.fixedIso F) x.obj y.obj (e.ambientIso x.raw.ambient)
      (e.ambientIso y.raw.ambient) f).fst.iso.app (vertex R a)).hom.base) =
        (f.fst.iso.app (vertex R a)).hom.base :=
  e.base e (x.raw.ambient.node a) (y.raw.ambient.node a) (f.fst.iso.app (vertex R a)).hom

/-- Transport all and only the allowed comparisons in the original completion
groupoid. No uniqueness assumption on the names of theory tuples is needed. -/
noncomputable def completionSquares : (x ⟶ y) ≃ e.CompletionSquare d x y :=
  (Diagram.Fixed.Solution.homEquiv x y).trans
    (Equiv.sigmaCongrRight fun _ =>
      Equiv.subtypeEquiv (Alias.completionHom (d.fixedIso F) x.obj y.obj
        (e.ambientIso x.raw.ambient) (e.ambientIso y.raw.ambient))
        fun f => forall_congr' fun a =>
          ⟨fun h => (e.comparison_base d x y f a).trans h,
            fun h => (e.comparison_base d x y f a).symm.trans h⟩)

/-- Realization in the actual renamed two-fiber preserves identity arrows,
composition and therefore inverses of all accepted completion comparisons. -/
noncomputable def completionFunctor (F : D.Fixed ι) :
    F.Solution ⥤ DiagramCompletion ι (d.fixedDiagram F) where
  obj := e.movedCompletion d
  map {x y} f := (e.completionSquares d x y f).2.val
  map_id x := by
    let G := Diagram.Fixed.Solution.native F
    change Alias.completionHom (d.fixedIso F) x.obj x.obj (e.ambientIso x.raw.ambient)
      (e.ambientIso x.raw.ambient) (G.map (𝟙 x)) = _
    rw [G.map_id]
    exact endpoint_id (diagramRestriction ι) (Core.isoMk (d.fixedIso F)) x.obj
      (Core.isoMk (e.ambientIso x.raw.ambient))
  map_comp {x y z} f g := by
    let G := Diagram.Fixed.Solution.native F
    change Alias.completionHom (d.fixedIso F) x.obj z.obj (e.ambientIso x.raw.ambient)
      (e.ambientIso z.raw.ambient) (G.map (f ≫ g)) = _
    rw [G.map_comp]
    exact endpoint_comp (diagramRestriction ι) (Core.isoMk (d.fixedIso F)) x.obj y.obj
      (Core.isoMk (e.ambientIso x.raw.ambient)) (Core.isoMk (e.ambientIso y.raw.ambient))
      z.obj (Core.isoMk (e.ambientIso z.raw.ambient)) (G.map f) (G.map g)

section Records

variable {Q : Type b} {Q' : Type c} {U : Q → Type m}
variable (H : Restrictions F.Solution (Choice U))
variable (q : Q ≃ Q') (U' : Q' → Type n)

/-- A renamed native completion with its parameter and selected witness, subject
to the original admissibility and evaluation conditions. -/
noncomputable abbrev CompletionRecord :=
  {p : e.Completion d F × Choice U' //
    H.objects.valid ((e.completionEquiv d F).symm p.1,(choicesEquiv q).symm p.2)}

/-- Theorem 23.2 gives exact recovery of the complete native record on the new
carriers, with its independently chosen parameter and witness. -/
noncomputable def completionRecords : H.Record ≃ e.CompletionRecord d H q U' :=
  records H (e.completionEquiv d F) (choicesEquiv q)

variable {U'} (names : ∀ a, U a ≃ U' (q a)) (i j k : H.Record)

/-- Each comparison retains the permitted theory tuple, the actual fixed
comparison and the full correspondence of the selected witness data. -/
noncomputable abbrev CompletionComparison :=
  {p : e.CompletionSquare d i.data.1 j.data.1 ×
      (choicesEquiv (W' := U') q i.data.2 ⟶ choicesEquiv q j.data.2) //
    (H.compare i.data j.data).valid
      ((e.completionSquares d i.data.1 j.data.1).symm p.1,(witnessEquiv q names _ _).symm p.2)}

/-- Theorem 23.2 recovers every Hom of the renamed completion problem with the
specified theory types and all the additional comparison tests. -/
noncomputable def completionHom : (i ⟶ j) ≃ e.CompletionComparison d H q names i j :=
  comparisons H i j (e.completionSquares d _ _) (witnessEquiv q names _ _)

/-- Read the type tag, actual comparison and witness bijection of each transported Hom. -/
theorem completion_hom_val (f : i ⟶ j) :
    (e.completionHom d H q names i j f).val.1.1 = f.val.1.val.val.1 ∧
    (e.completionHom d H q names i j f).val.1.2.val = (e.completionFunctor d F).map f.val.1 ∧
    (e.completionHom d H q names i j f).val.2 = witnessEquiv q names _ _ f.val.2 :=
  ⟨rfl,rfl,rfl⟩

variable (t : D.Tests R) (J : Catalogue I) (C : Catalogue P) (eq : TheoryEquality L)
variable (w : Batch (Choice U))

/-- Every accepted original completion on the alternate carriers has a representative
in the finite output, including its fixed identification and selected witness. -/
theorem completion_represented (p : e.CompletionRecord d H q U') :
    ∃ i ∈ (Search.completion F t J C eq w H).output.objects.values,
      e.completionRecords d H q U' i = p :=
  represented _ (e.completionRecords d H q U') p

/-- The returned finite comparison list contains a representative for each
accepted natural comparison together with its particular witness bijection. -/
theorem completion_arrow (p : e.CompletionComparison d H q names i j) :
    ∃ f ∈ ((Search.completion F t J C eq w H).output.arrows i j).values,
      e.completionHom d H q names i j f = p :=
  arrow_mem _ (e.completionHom d H q names i j) p

/-- Composition on the renamed diagram is exactly composition of the allowed
theory names, natural comparisons in the actual fixed fiber and witness maps. -/
theorem completion_comp (f : i ⟶ j) (g : j ⟶ k) :
    let p := (e.completionHom d H q names i j f).val
    let r := (e.completionHom d H q names j k g).val
    let h := (e.completionHom d H q names i k (f ≫ g)).val
    h.1.1 = p.1.1 ≫ r.1.1 ∧ h.1.2.val = p.1.2.val ≫ r.1.2.val ∧ h.2 = p.2 ≫ r.2 :=
  ⟨rfl, (e.completionFunctor d F).map_comp f.val.1 g.val.1,
    witness_comp q names f.val.2 g.val.2⟩

/-- Every pair of composable renamed arrows has its composition row in the
same run, with its three components computed by `completion_comp`. -/
theorem completion_row (p : e.CompletionComparison d H q names i j)
    (r : e.CompletionComparison d H q names j k) :
    let f := (e.completionHom d H q names i j).symm p
    let g := (e.completionHom d H q names j k).symm r
    ⟨i,j,k,f,g,f ≫ g⟩ ∈ (Search.completion F t J C eq w H).output.compositions :=
  row_mem _ (e.completionHom d H q names i j) (e.completionHom d H q names j k) p r

end Records

end SHIGURE.FiniteDetermination.Search.Alias.Carriers
