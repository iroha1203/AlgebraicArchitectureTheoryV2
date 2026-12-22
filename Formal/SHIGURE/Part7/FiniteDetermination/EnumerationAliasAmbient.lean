import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationAliasRecords

/-! # Renaming the ambient and fixed diagrams of Theorem 23.2

## Implementation notes

Start with a type, arbitrary lawful models and all semantic generator arrows
over the declared translations. Conjugation along each path preserves and
reflects every relation. Uniqueness of extension along the presentation
then gives the correspondence for arbitrary actual functors. Assuming the
renamed functor came from an accepted table would omit surjectivity.

The fixed part uses the independent graph of Definition 8.11. Transport
the given functor on all of its arrows, avoiding any enumeration of its
relations or of the arrows of either quotient category.
-/

universe u v w r s t z k l

namespace SHIGURE.FiniteDetermination.Search.Alias.Carriers

open CategoryTheory Observation Labeling Presentation

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}
variable {P : Type r} [Groupoid.{s} P] {V : Type t} [Quiver.{z} V]
variable (e : Carriers L) (D : Diagram L P V) (R : HomRel (Paths V))

/-- The original assignment of theories, words and type comparisons on the new inventories. -/
def diagrams : Diagram e.labels P V := ⟨D.index,D.word,D.square⟩

/-- Expose the independent vertex and edge choices in the original semantic assignment.
This dependent sum allows the vertex models to change before transporting the edges. -/
private noncomputable def fields :
    D.NativeData ≃ Σ p : P, Σ v : ∀ a, (D.input p a).Lawful,
      ∀ j : Generators.Edge V,
        (D.input p j.1).Over (D.input p j.2.1) (D.word p j) (v j.1) (v j.2.1) where
  toFun x := ⟨x.tag,x.value,x.edge⟩
  invFun p := ⟨p.1,p.2.1,p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A bijection of arbitrary native assignments. Every vertex moves by its
own carrier and slot names, while every edge keeps its prescribed interpretation. -/
noncomputable def assignments : D.NativeData ≃ (e.diagrams D).NativeData :=
  (fields D).trans ((Equiv.sigmaCongrRight fun p =>
    Equiv.sigmaCongr (Equiv.piCongrRight fun a => e.models ((D.index a).obj p))
      fun v => Equiv.piCongrRight fun j =>
        Inventory.renamedOver (e.rename _) (e.rename _) (v j.1) (v j.2.1) (D.word p j)).trans
    (fields (e.diagrams D)).symm)

variable {D}

/-- The vertex isomorphism for an assignment before checking its path relations. -/
noncomputable def vertexIso (x : D.NativeData) (a : V) :
    x.quiver.obj a ≅ (e.assignments D x).quiver.obj a :=
  Inventory.renameEndpoint (e.rename ((D.index a).obj x.tag)) (x.value a)

/-- Conjugation of all semantic path composites follows from its formula on
the named edges. In particular arbitrary noninvertible edges are permitted. -/
theorem path_map (x : D.NativeData) {a b : V} (p : Quiver.Path a b) :
    (Paths.lift (e.assignments D x).quiver).map p =
      (e.vertexIso x a).homCongr (e.vertexIso x b) ((Paths.lift x.quiver).map p) := by
  induction p with
  | nil =>
    change 𝟙 _ = (e.vertexIso x a).homCongr (e.vertexIso x a) (𝟙 _)
    rw [Iso.homCongr_apply, Category.id_comp, Iso.inv_hom_id]
  | cons p f ih =>
    rw [Paths.lift_cons, Paths.lift_cons, ih, Iso.homCongr_comp]
    rfl

variable {R}

/-- Both directions of relation preservation are required for recovery on other names. -/
theorem equation_iff (x : D.NativeData) (h : Equation R) :
    (Paths.lift (e.assignments D x).quiver).map h.2.2.val.1 =
      (Paths.lift (e.assignments D x).quiver).map h.2.2.val.2 ↔
    (Paths.lift x.quiver).map h.2.2.val.1 = (Paths.lift x.quiver).map h.2.2.val.2 := by
  rw [e.path_map, e.path_map]
  exact ((e.vertexIso x h.1).homCongr (e.vertexIso x h.2.1)).injective.eq_iff

/-- A genuine diagram induces all path equations on its given generators. -/
private theorem read_relations (x : D.NativeData)
    (X : {X : Shape R ⥤ TotalModel.{u} // read R X = x.quiver}) (h : Equation R) :
    (Paths.lift x.quiver).map h.2.2.val.1 = (Paths.lift x.quiver).map h.2.2.val.2 := by
  rw [← X.property]
  exact read_equation R X.val h

variable (R)

/-- The equivalence on extensions uses the path formula in both directions.
Uniqueness of the quotient lift recovers the original functors exactly. -/
noncomputable def extensions (x : D.NativeData) :
    {X : Shape R ⥤ TotalModel.{u} // read R X = x.quiver} ≃
    {Y : Shape R ⥤ TotalModel.{u} // read R Y = (e.assignments D x).quiver} where
  toFun X := ⟨lift R (e.assignments D x).quiver
    (fun h => (e.equation_iff x h).mpr (read_relations x X h)), Paths.lift_spec _⟩
  invFun Y := ⟨lift R x.quiver (fun h => (e.equation_iff x h).mp
    (read_relations (e.assignments D x) Y h)), Paths.lift_spec _⟩
  left_inv X := Subtype.ext (unique R _ (read_relations x X) X.val X.property).symm
  right_inv Y := Subtype.ext (unique R _ (read_relations (e.assignments D x) Y) Y.val Y.property).symm

variable (D) in
/-- Theorem 23.2 for ambient diagrams on same-size carriers. The range includes
all original functors agreeing with their actual semantic generator assignments. -/
noncomputable def ambient : D.Solution R ≃ (e.diagrams D).Native R :=
  (D.nativeEquiv R).trans (Equiv.sigmaCongr (e.assignments D) (e.extensions R))

variable {R}

/-- The renamed functor on each generator is precisely the prescribed conjugate. -/
theorem ambient_edge (x : D.Solution R) (j : Generators.Edge V) :
    (e.ambient D R x).2.val.map (edge R j.2.2) =
      (e.iso (x.node j.1)).homCongr (e.iso (x.node j.2.1))
        (x.diagram.map (edge R j.2.2)) := by
  rw [x.diagram_edge]
  exact lift_edge R (e.assignments D x.data).quiver
    (fun h => (e.equation_iff x.data h).mpr (x.equation h)) j.2.2

/-- The individual vertex aliases give a natural isomorphism on every ambient
arrow, including composites in the quotient of the free path category. -/
noncomputable def ambientIso (x : D.Solution R) : x.diagram ≅ (e.ambient D R x).2.val :=
  assembleEdges x.diagram (e.ambient D R x).2.val (fun a => e.iso (x.node a)) (by
    intro j
    rw [e.ambient_edge, Iso.homCongr_apply, Iso.hom_inv_id_assoc])

/-- Each component of the ambient natural isomorphism is exactly the chosen sort renaming. -/
theorem ambient_component (x : D.Solution R) (a : V) :
    (e.ambientIso x).app (vertex R a) = e.iso (x.node a) := rfl

variable {W : Type k} [Quiver.{l} W] {K : HomRel (Paths W)}
variable {ι : Shape K ⥤ Shape R} (F : D.Fixed ι)

/-- Move the independently specified fixed functor of Definition 8.11, with
a separate inventory of names for all of its vertices. -/
noncomputable def fixedDiagram : Shape K ⥤ TotalModel.{u} :=
  Alias.diagram F.diagram (fun a => (e.node (F.values.node a.as)).obj)
    (fun a => e.iso (F.values.node a.as))

/-- The whole fixed natural comparison is constructed from the given fixed data. -/
noncomputable def fixedIso : F.diagram ≅ e.fixedDiagram F :=
  diagramIso F.diagram (fun a => (e.node (F.values.node a.as)).obj)
    (fun a => e.iso (F.values.node a.as))

/-- In particular every independently listed fixed edge has its conjugated
semantic state map and the original word translation. -/
theorem fixed_edge (j : Generators.Edge W) :
    (e.fixedDiagram F).map (edge K j.2.2) =
      (e.iso (F.values.node j.1)).homCongr (e.iso (F.values.node j.2.1)) (F.values.hom j) := by
  rw [← F.diagram_edge]
  rfl

end SHIGURE.FiniteDetermination.Search.Alias.Carriers
