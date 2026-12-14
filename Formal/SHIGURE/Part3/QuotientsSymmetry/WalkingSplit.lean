import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.CategoryTheory.Quotient
import Formal.SHIGURE.Part3.QuotientsSymmetry.SplittingIdempotents

/-! # The fixed split-diagram shape

Chapter 9.3 presents `J_split` by two vertices, quotient and section arrows,
and the single equation `s ≫ q = id`. Paths and their relation quotient are
the actual mathlib constructions. Functors from this shape encode the full
split-diagram category, including arbitrary natural transformations.

## Implementation notes

The primitive relation is indexed by its two endpoint vertices. Its sole
constructor places the section equation at the quotient vertex, so eliminating
a relation also identifies its endpoints. This expresses the single path Law
directly; heterogeneous equality of path values alone does not supply the
endpoint identifications needed to interpret the relation in a category.
-/

universe u v

namespace SHIGURE.QuotientsSymmetry.WalkingSplit

open CategoryTheory

/-- The two vertices of the split-diagram presentation. -/
inductive Vertex
  /-- Original state object. -/
  | source
  /-- Quotient object. -/
  | target

/-- In §9.3 the two edges point in opposite directions so choosing a representative then taking its
quotient forms a loop. -/
inductive Edge : Vertex → Vertex → Type
  /-- The quotient arrow. -/
  | q : Edge .source .target
  /-- The representative-selection arrow. -/
  | s : Edge .target .source

/-- The quiver in §9.3 lets the free path category form composites of the two generators before
imposing the section Law. -/
instance quiver : Quiver Vertex := ⟨Edge⟩

/-- The path that first chooses a representative and then takes its quotient. -/
def sectionPath : Quiver.Path Vertex.target Vertex.target :=
  (Quiver.Hom.toPath Edge.s).comp (Quiver.Hom.toPath Edge.q)

/-- The single primitive path Law at its specified quotient endpoint. -/
inductive relations : HomRel (Paths Vertex)
  /-- Choosing a representative and taking its quotient is the identity. -/
  | section : relations sectionPath
      (Quiver.Path.nil : Quiver.Path Vertex.target Vertex.target)

/-- The shape of §9.3 imposes the single section Law by quotienting paths, so each diagram
interprets a splitting. -/
abbrev Shape := CategoryTheory.Quotient relations

/-- Vertex zero of §9.3 specifies the object held fixed when completions range over all splittings
of a given source. -/
def source : Shape := (CategoryTheory.Quotient.functor relations).obj Vertex.source

/-- Vertex one of §9.3 records the quotient object where the section followed by the quotient must
act as the identity. -/
def target : Shape := (CategoryTheory.Quotient.functor relations).obj Vertex.target

/-- The image of the forward edge in §9.3 is the arrow retained when a completion fixes the entire
quotient diagram. -/
def q : source ⟶ target :=
  (CategoryTheory.Quotient.functor relations).map (Quiver.Hom.toPath Edge.q)

/-- The reverse generator in §9.3 is the missing arrow whose image selects representatives for a
fixed quotient. -/
def s : target ⟶ source :=
  (CategoryTheory.Quotient.functor relations).map (Quiver.Hom.toPath Edge.s)

/-- The primitive presentation imposes precisely the split equation. -/
theorem section_q : s ≫ q = 𝟙 target := by
  change (CategoryTheory.Quotient.functor relations).map sectionPath =
    (CategoryTheory.Quotient.functor relations).map Quiver.Path.nil
  exact CategoryTheory.Quotient.sound relations relations.section

variable {C : Type u} [Category.{v} C]

/-- A split diagram interprets the two primitive arrows directly. -/
def edgeInterpretation (Z : Splitting C) : Vertex ⥤q C where
  obj v := match v with | .source => Z.source | .target => Z.target
  map e := match e with | .q => Z.q | .s => Z.s

/-- Its path interpretation satisfies the specified path Law. -/
theorem pathInterpretation_respects (Z : Splitting C)
    (x y : Paths Vertex) (p r : x ⟶ y) (h : relations p r) :
    (Paths.lift (edgeInterpretation Z)).map p = (Paths.lift (edgeInterpretation Z)).map r := by
  cases h
  change (𝟙 Z.target ≫ Z.s) ≫ Z.q = 𝟙 Z.target
  rw [Category.id_comp]
  exact Z.section_q

/-- The actual functor of the split-diagram presentation. -/
def diagram (Z : Splitting C) : Shape ⥤ C :=
  CategoryTheory.Quotient.lift relations (Paths.lift (edgeInterpretation Z))
    (pathInterpretation_respects Z)

/-- The `J_split` interpretation reads its quotient generator as the supplied quotient.
The normal form removes the presentation's two path/quotient lifts. -/
@[simp] theorem diagram_map_q (Z : Splitting C) : (diagram Z).map q = Z.q := by
  simp only [diagram, q, CategoryTheory.Quotient.lift_map_functor_map,
    Paths.lift_toPath, edgeInterpretation]

/-- The `J_split` interpretation reads its section generator as the supplied section.
The normal form removes the presentation's two path/quotient lifts. -/
@[simp] theorem diagram_map_s (Z : Splitting C) : (diagram Z).map s = Z.s := by
  simp only [diagram, s, CategoryTheory.Quotient.lift_map_functor_map,
    Paths.lift_toPath, edgeInterpretation]

/-- Evaluation at the two vertices and primitive arrows recovers a split quotient. -/
def evaluateDiagram (F : Shape ⥤ C) : Splitting C where
  source := F.obj source
  target := F.obj target
  q := F.map q
  s := F.map s
  section_q := by rw [← F.map_comp, section_q, F.map_id]

/-- Components on the generator vertices used in the path naturality proof. -/
private def comparisonComponent {Z Z' : Splitting C} (f : Z ⟶ Z') (x : Vertex) :
    (edgeInterpretation Z).obj x ⟶ (edgeInterpretation Z').obj x :=
  match x with | .source => f.sourceMap | .target => f.targetMap

/-- Path induction extends the two squares in (9.5) to the naturality needed for comparisons of
split diagrams. -/
private theorem comparison_path {Z Z' : Splitting C} (f : Z ⟶ Z')
    {x y : Paths Vertex} (p : x ⟶ y) :
    (Paths.lift (edgeInterpretation Z)).map p ≫ comparisonComponent f y =
      comparisonComponent f x ≫ (Paths.lift (edgeInterpretation Z')).map p := by
  induction p with
  | nil =>
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | @cons y z p e ih =>
    have he : (edgeInterpretation Z).map e ≫ comparisonComponent f z =
        comparisonComponent f y ≫ (edgeInterpretation Z').map e := by
      cases e
      · exact f.quotient_comm
      · exact f.section_comm
    rw [Paths.lift_cons, Paths.lift_cons, Category.assoc, he, ← Category.assoc, ih,
      Category.assoc]

/-- A comparison of split quotients gives the components of a natural transformation. -/
def diagramComparison {Z Z' : Splitting C} (f : Z ⟶ Z') : diagram Z ⟶ diagram Z' where
  app x := by
    rcases x with ⟨x⟩
    cases x with
    | source => exact f.sourceMap
    | target => exact f.targetMap
  naturality := by
    intro ⟨x⟩ ⟨y⟩ k
    refine Quot.inductionOn k ?_
    intro p
    cases x <;> cases y <;> exact comparison_path f p

/-- The entire category of split diagrams maps to the entire functor category. -/
def diagrams : Splitting C ⥤ (Shape ⥤ C) where
  obj := diagram
  map := diagramComparison
  map_id := by
    intro Z
    apply NatTrans.ext
    funext ⟨x⟩
    cases x <;> rfl
  map_comp := by
    intro Z Z' Z'' f g
    apply NatTrans.ext
    funext ⟨x⟩
    cases x <;> rfl

/-- Reading generator components recovers every split-diagram comparison. -/
private def comparisonOfDiagram {Z Z' : Splitting C} (τ : diagram Z ⟶ diagram Z') :
    Z ⟶ Z' where
  sourceMap := τ.app source
  targetMap := τ.app target
  quotient_comm := by
    simpa only [diagram_map_q] using τ.naturality q
  section_comm := by
    simpa only [diagram_map_s] using τ.naturality s

/-- Evaluation and interpretation recover every functor of the presentation. -/
private theorem diagram_evaluate (F : Shape ⥤ C) : diagram (evaluateDiagram F) = F := by
  apply CategoryTheory.Quotient.lift_unique' relations
  refine Paths.ext_functor (by funext x; cases x <;> rfl) ?_
  intro x y e
  cases e with
  | q =>
    simpa only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id] using
      diagram_map_q (evaluateDiagram F)
  | s =>
    simpa only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id] using
      diagram_map_s (evaluateDiagram F)

/-- This presentation recovers all split diagrams and all their comparison maps. -/
theorem diagrams_isEquivalence : (diagrams (C := C)).IsEquivalence := by
  let ff : (diagrams (C := C)).FullyFaithful :=
    { preimage := comparisonOfDiagram
      map_preimage := fun τ => by
        apply NatTrans.ext
        funext ⟨x⟩
        cases x <;> rfl
      preimage_map := fun f => by
        apply Splitting.Hom.ext <;> rfl }
  exact
    { faithful := ff.faithful
      full := ff.full
      essSurj := ⟨fun F => ⟨evaluateDiagram F, ⟨eqToIso (diagram_evaluate F)⟩⟩⟩ }

/-- The `J_split` functor category is equivalent to Definition 9.7's splitting category. -/
noncomputable def diagramsEquivalence : Splitting C ≌ (Shape ⥤ C) := by
  letI := diagrams_isEquivalence (C := C)
  exact (diagrams (C := C)).asEquivalence

/-- The fixed subdiagram that contains only the original-state vertex. -/
def sourceInclusion : Discrete PUnit ⥤ Shape := Discrete.functor (fun _ => source)

/-- The vertices of the fixed quotient-arrow subdiagram. -/
inductive QuotientVertex
  /-- Original-state vertex. -/
  | source
  /-- Quotient vertex. -/
  | target

/-- Only the quotient arrow is fixed in this subdiagram. -/
inductive QuotientEdge : QuotientVertex → QuotientVertex → Type
  /-- Fixed quotient generator. -/
  | q : QuotientEdge .source .target

/-- The single forward edge in §9.3 fixes both endpoints and their quotient map while leaving the
section for the completion. -/
instance quotientQuiver : Quiver QuotientVertex := ⟨QuotientEdge⟩

/-- The fixed quotient-arrow subcategory has no additional relations. -/
abbrev QuotientShape := Paths QuotientVertex

/-- Include both vertices and only the quotient arrow in `J_split`. -/
def quotientInclusion : QuotientShape ⥤ Shape :=
  Paths.lift
    { obj := fun v => match v with | .source => source | .target => target
      map := fun e => match e with | .q => q }

/-- A fixed quotient arrow is an actual diagram on the fixed subcategory. -/
def quotientDiagram {S Q : C} (f : S ⟶ Q) : QuotientShape ⥤ C :=
  Paths.lift
    { obj := fun v => match v with | .source => S | .target => Q
      map := fun e => match e with | .q => f }

end SHIGURE.QuotientsSymmetry.WalkingSplit
