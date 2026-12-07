import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitivePolynomialDiagramMode
import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.FinitePolynomialDiagramData
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialMixedComparisonDescent
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFreeCharts
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
import Mathlib.CategoryTheory.PathCategory.MorphismProperty

/-! # Native descent of the original finite polynomial diagram

The finite presentation of Definition 8.5 keeps every original vertex and
generator. C2 generates each vertex once from its independent ordinary
descent datum, and each mixed edge uses those very same generated endpoints.
D2's bounded-change classifier enters the existing native polynomial total
row without imposing degree preservation on interpretation pullback.

Implementation notes: local data and their overlap/path equations are
separate. The meaning category is the existing independent total model
category. Neither a completed global functor nor an effectivity comparison
is an input. Chart point, scalar unit and inverse-coordinate descent belong
to the separate chart leaf and are not duplicated here.
-/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent Opposite
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialRealizations

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
  {X : Scheme.{u}} (cover : FppfCover.{u,v} X)

/-- The original vertex equation theory, with its original polynomial-vocabulary conditions. -/
def polynomialCandidateVertexTheory (a : P.shape.Vertex) : PolynomialTheory :=
  ⟨P.theory a, P.relationEmpty a, P.partialEmpty a⟩

/-- Original local models, all original transitions and independently supplied mixed primitive H at every generator. -/
structure PolynomialCandidateLocalDiagram where
  /-- The original ordinary descent datum at each shared vertex. -/
  vertex : ∀ a, FppfPolynomialDescentData (P.theory a) (P.rank a) (P.degree a).toSheaf cover
  /-- Every original local sheaf H is supplied before any global edge is generated. -/
  edge : ∀ (e : P.shape.Edge) (r : cover.I₀),
    SheafPolynomialChange (P.interpretation e) ((vertex e.1).obj r) ((vertex e.2.1).obj r)

namespace PolynomialCandidateLocalDiagram
variable {P cover} (D : PolynomialCandidateLocalDiagram P cover)

/-- The original local model is packaged once and shared by every incident edge and its counit. -/
def localVertex (r : cover.I₀) (a : P.shape.Vertex) :
    TotalCategory (sheafPolynomialDiagramSemantics (cover.X r)) :=
  ⟨polynomialCandidateVertexTheory P a,
    LocallyFreePolynomialModels.ofBounded (T := (polynomialCandidateVertexTheory P a).obj) ((D.vertex a).obj r)⟩

/-- The shared local vertex keeps the original theory index. -/
theorem localVertex_base (r : cover.I₀) (a : P.shape.Vertex) :
    (D.localVertex r a).base = polynomialCandidateVertexTheory P a := rfl

/-- The shared local vertex retains the full native presentation of the original bounded model. -/
theorem localVertex_fiber (r : cover.I₀) (a : P.shape.Vertex) :
    (D.localVertex r a).fiber =
      (show (sheafPolynomialDiagramSemantics (cover.X r)).obj ⟨op (polynomialCandidateVertexTheory P a)⟩ from
        LocallyFreePolynomialModels.ofBounded (T := (polynomialCandidateVertexTheory P a).obj) ((D.vertex a).obj r)) := rfl

/-- Original local bounded vertices and mixed H enter D2's actual native row unchanged. -/
def localEdges (r : cover.I₀) : P.shape.Vertex ⥤q TotalCategory (sheafPolynomialDiagramSemantics (cover.X r)) where
  obj := D.localVertex r
  map {a b} f := boundedSheafPolynomialPrimitiveEdge (X := cover.X r)
    (S := polynomialCandidateVertexTheory P a) (T := polynomialCandidateVertexTheory P b)
    (m := P.rank a) (n := P.rank b) (d := (P.degree a).toSheaf) (e := (P.degree b).toSheaf)
    (P.interpretation ⟨a, b, f⟩)
    ((D.vertex a).obj r) ((D.vertex b).obj r) (D.edge ⟨a, b, f⟩ r)

/-- D2's original inverse recovers every local raw mixed H between the same shared local vertices. -/
theorem localEdges_raw (r : cover.I₀) (e : P.shape.Edge) :
    (LocallyFreePolynomialModels.boundedChangeHomEquiv (P.interpretation e)
      ((D.vertex e.1).obj r) ((D.vertex e.2.1).obj r)).symm
        ((D.localEdges r).map e.2.2).fiber = D.edge e r :=
  boundedSheafPolynomialPrimitiveEdge_raw_recovery (X := cover.X r)
    (S := polynomialCandidateVertexTheory P e.1) (T := polynomialCandidateVertexTheory P e.2.1)
    (m := P.rank e.1) (n := P.rank e.2.1) (d := (P.degree e.1).toSheaf) (e := (P.degree e.2.1).toSheaf)
    (P.interpretation e) ((D.vertex e.1).obj r) ((D.vertex e.2.1).obj r) (D.edge e r)

/-- Read every original local path in the actual native row, including arbitrarily long paths. -/
def localPaths (r : cover.I₀) := Paths.lift (D.localEdges r)

/-- Exactly the original edge-overlap squares and the original finite family of named path equations. -/
structure Laws : Prop where
  /-- Each independent mixed edge commutes with the two original vertex transition families. -/
  edge (e : P.shape.Edge) : PolynomialMixedCompatible
    (P.equation e.1) (P.equation e.2.1) (P.rank e.1) (P.rank e.2.1)
    (P.degree e.1).toSheaf (P.degree e.2.1).toSheaf cover
    (D.vertex e.1) (D.vertex e.2.1) (P.interpretation e) (D.edge e)
  /-- Every original named relation holds before quotienting the local path action. -/
  relation (r : cover.I₀) : P.shape.RespectsRelations (D.localPaths r)

/-- Assemble the two original conditions at abstract fixed data before specializing the whole Laws value. -/
theorem lawsOfConditions
    (edgeConditions : ∀ e : P.shape.Edge, PolynomialMixedCompatible
      (P.equation e.1) (P.equation e.2.1) (P.rank e.1) (P.rank e.2.1)
      (P.degree e.1).toSheaf (P.degree e.2.1).toSheaf cover
      (D.vertex e.1) (D.vertex e.2.1) (P.interpretation e) (D.edge e))
    (relationConditions : ∀ r : cover.I₀, P.shape.RespectsRelations (D.localPaths r)) :
    D.Laws where
  edge := edgeConditions
  relation := relationConditions

/-- Each original shared vertex has one actual globally generated model, reused by all incident edges. -/
def descendedModel (a : P.shape.Vertex) : SheafPolynomialModel X (P.theory a) (P.rank a) (P.degree a).toSheaf :=
  polynomialDescendedModel (P.equation a) (P.rank a) (P.degree a).toSheaf cover (D.vertex a)

/-- The one original descended model is packaged once for every global incident edge and its counit. -/
def globalVertex (a : P.shape.Vertex) : TotalCategory (sheafPolynomialDiagramSemantics X) :=
  ⟨polynomialCandidateVertexTheory P a,
    LocallyFreePolynomialModels.ofBounded (T := (polynomialCandidateVertexTheory P a).obj) (D.descendedModel a)⟩

/-- The shared global vertex keeps the original theory index. -/
theorem globalVertex_base (a : P.shape.Vertex) :
    (D.globalVertex a).base = polynomialCandidateVertexTheory P a := rfl

/-- The shared global vertex retains the full original descended model, including its rank and Laws. -/
theorem globalVertex_fiber (a : P.shape.Vertex) :
    (D.globalVertex a).fiber =
      (show (sheafPolynomialDiagramSemantics X).obj ⟨op (polynomialCandidateVertexTheory P a)⟩ from
        LocallyFreePolynomialModels.ofBounded (T := (polynomialCandidateVertexTheory P a).obj) (D.descendedModel a)) := rfl

/-- C2 generates the whole original mixed H on precisely those shared generated endpoints. -/
def descendedChange (law : D.Laws) (e : P.shape.Edge) :
    SheafPolynomialChange (P.interpretation e) (D.descendedModel e.1) (D.descendedModel e.2.1) :=
  polynomialMixedDescendedChange (P.equation e.1) (P.equation e.2.1)
    (P.rank e.1) (P.rank e.2.1) (P.degree e.1).toSheaf (P.degree e.2.1).toSheaf
    cover (D.vertex e.1) (D.vertex e.2.1) (P.interpretation e) (D.edge e) (law.edge e)

/-- The original native generator action is generated directly from C2 models and the completed D2 all-Hom classifier. -/
def descendedEdges (law : D.Laws) : P.shape.Vertex ⥤q TotalCategory (sheafPolynomialDiagramSemantics X) where
  obj := D.globalVertex
  map {a b} f := boundedSheafPolynomialPrimitiveEdge (X := X)
    (S := polynomialCandidateVertexTheory P a) (T := polynomialCandidateVertexTheory P b)
    (m := P.rank a) (n := P.rank b) (d := (P.degree a).toSheaf) (e := (P.degree b).toSheaf)
    (P.interpretation ⟨a, b, f⟩)
    (D.descendedModel a) (D.descendedModel b) (D.descendedChange law ⟨a, b, f⟩)

/-- D2's whole original-change inverse recovers the complete generated mixed H at each generator. -/
theorem descendedEdges_raw (law : D.Laws) (e : P.shape.Edge) :
    (LocallyFreePolynomialModels.boundedChangeHomEquiv (P.interpretation e)
      (D.descendedModel e.1) (D.descendedModel e.2.1)).symm
        ((D.descendedEdges law).map e.2.2).fiber = D.descendedChange law e :=
  boundedSheafPolynomialPrimitiveEdge_raw_recovery (X := X)
    (S := polynomialCandidateVertexTheory P e.1) (T := polynomialCandidateVertexTheory P e.2.1)
    (m := P.rank e.1) (n := P.rank e.2.1) (d := (P.degree e.1).toSheaf) (e := (P.degree e.2.1).toSheaf)
    (P.interpretation e) (D.descendedModel e.1) (D.descendedModel e.2.1) (D.descendedChange law e)

/-- Every global generator sheaf map recovers the original local map between its two actual C2 counits. -/
theorem descendedChange_recovers (law : D.Laws) (e : P.shape.Edge) (r : cover.I₀) (s) :
    (Scheme.Modules.pullback (cover.f r)).map ((D.descendedChange law e).onSort s) =
      (polynomialMixedNormalizedLocalChange (P.equation e.1) (P.equation e.2.1)
        (P.rank e.1) (P.rank e.2.1) (P.degree e.1).toSheaf (P.degree e.2.1).toSheaf
        cover (D.vertex e.1) (D.vertex e.2.1) (P.interpretation e) (D.edge e) r).onSort s :=
  polynomialMixedDescendedChange_onSort _ _ _ _ _ _ _ _ _ _ _ _ _ _

end PolynomialCandidateLocalDiagram

namespace PolynomialCandidateNativeDescentGate
open PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
open PolynomialRealizations.SheafPolynomialQuadraticExamples PolynomialRealizations.ActualModelExamples

/-- Two independently named vertices of the original finite parallel-edge presentation. -/
inductive Vertex
  | source
  | target
  deriving DecidableEq, Fintype

/-- The two raw generators exist exactly between the two independently named vertices. -/
local instance vertexQuiver : Quiver Vertex :=
  ⟨fun a b => PLift (a = .source ∧ b = .target) × Bool⟩

/-- Two original parallel generators and one genuinely tested named path relation. -/
def shape : FiniteDiagramPresentation.{0} where
  Vertex := Vertex
  quiver := vertexQuiver
  vertexFinite := inferInstance
  generatorFinite := by
    change Finite (Σ a : Vertex, Σ b : Vertex, PLift (a = .source ∧ b = .target) × Bool)
    infer_instance
  RelationName := Unit
  relationFinite := inferInstance
  source _ := .source
  target _ := .target
  left _ := (Quiver.Path.nil.cons (⟨by constructor <;> rfl⟩, false))
  right _ := (Quiver.Path.nil.cons (⟨by constructor <;> rfl⟩, true))

/-- The original quadratic numerical bounds, in the finite primitive-coordinate vocabulary. -/
def degree : PrimitiveDegreeBounds signature := ⟨quadraticBounds.total, quadraticBounds.quantity⟩

/-- A genuine PolynomialDiagramSpec with its nonempty original Law, two vertices, two generators and a named relation. -/
def spec : PolynomialDiagramSpec ℤ where
  shape := shape
  signature _ := signature
  sortFinite _ := by
    change Finite SortName
    apply Finite.of_surjective (fun i : Fin 3 => if i = 0 then SortName.state else if i = 1 then .parameter else .value)
    intro s
    cases s with
    | state => exact ⟨0, by decide⟩
    | parameter => exact ⟨1, by decide⟩
    | value => exact ⟨2, by decide⟩
  totalFinite _ := by
    change Finite Total
    apply Finite.of_surjective (fun i : Fin 3 => if i = 0 then Total.mix else if i = 1 then .zero else .observe)
    intro f
    cases f with
    | mix => exact ⟨0, by decide⟩
    | zero => exact ⟨1, by decide⟩
    | observe => exact ⟨2, by decide⟩
  quantityFinite _ := by
    change Finite Unit
    infer_instance
  relationEmpty _ := inferInstance
  partialEmpty _ := inferInstance
  LawName _ := Unit
  lawFinite _ := inferInstance
  equation _ := actualEquations
  rank _ _ := 1
  degree _ := degree
  interpretation _ := Interpretation.identity theory
  relationTyping _ := Interpretation.Equivalent.refl _
  sharedSorts _ := ∅
  sharedRanks _ _ h := False.elim h
  FixedBlock := Empty
  fixedBlockFinite := inferInstance
  fixedVertex f := nomatch f
  fixedSignature f := nomatch f
  fixedNames f := nomatch f
  fixedRank f := nomatch f
  fixedRanks f := nomatch f
  fixedData f := nomatch f
  InverseName := Empty
  inverseFinite := inferInstance
  inverseMark f := nomatch f
  Parameter := Empty
  parameterFinite := inferInstance
  parameterVertex f := nomatch f
  parameterSort f := nomatch f
  EquationName := Empty
  equationFinite := inferInstance
  UnitName := Empty
  unitFinite := inferInstance
  extraEquation f := nomatch f
  unitValue f := nomatch f

/-- The actual D(2)/D(3) datum and its noninvertible primitive collapse populate both original generators. -/
def positive : PolynomialCandidateLocalDiagram spec localCover where
  vertex _ := localData
  edge _ := localPrimitiveChange

/-- Equal generator images give equal one-edge path images without reducing concrete native composition. -/
private theorem parallelPathImages {V C : Type*} [Quiver V] [Category C]
    (F : V ⥤q C) {a b : V} (f g : a ⟶ b) (h : F.map f = F.map g) :
    (Paths.lift F).map f.toPath = (Paths.lift F).map g.toPath := by
  rw [Paths.lift_toPath, Paths.lift_toPath]
  exact h

/-- The original shape's whole named-relation condition follows abstractly from its two generator images. -/
private theorem parallelShape_respectsRelations {C : Type*} [Category C]
    (F : Vertex ⥤q C)
    (h : F.map (show Vertex.source ⟶ Vertex.target from (⟨by constructor <;> rfl⟩, false)) =
      F.map (show Vertex.source ⟶ Vertex.target from (⟨by constructor <;> rfl⟩, true))) :
    shape.RespectsRelations (Paths.lift F) := by
  intro relation
  cases relation
  exact parallelPathImages F
    (show Vertex.source ⟶ Vertex.target from (⟨by constructor <;> rfl⟩, false))
    (show Vertex.source ⟶ Vertex.target from (⟨by constructor <;> rfl⟩, true)) h

/-- Preserve the original concrete edge-condition type before whole Laws assembly. -/
private theorem positive_edge_conditions : ∀ e : spec.shape.Edge, PolynomialMixedCompatible
    (spec.equation e.1) (spec.equation e.2.1) (spec.rank e.1) (spec.rank e.2.1)
    (spec.degree e.1).toSheaf (spec.degree e.2.1).toSheaf localCover
    (positive.vertex e.1) (positive.vertex e.2.1) (spec.interpretation e) (positive.edge e) :=
  fun _ => localMixedCompatible

/-- Preserve the original concrete named-relation type on the unchanged actual local paths. -/
private theorem positive_relation_conditions : ∀ r : localCover.I₀,
    spec.shape.RespectsRelations (positive.localPaths r) :=
  fun r => parallelShape_respectsRelations (positive.localEdges r) rfl

/-- Both the original overlap equations and the original parallel-path relation hold on the actual nonidentity local frames. -/
theorem positive_laws : positive.Laws :=
  PolynomialCandidateLocalDiagram.lawsOfConditions (P := spec) (cover := localCover) positive
    positive_edge_conditions positive_relation_conditions

/-- The full independent native generator family is generated from the original actual two-chart input. -/
def positiveEdges := positive.descendedEdges positive_laws

/-- The wrong family keeps all individually legal local models and primitive H, changing only their compatibility. -/
def negative : PolynomialCandidateLocalDiagram spec localCover where
  vertex _ := localData
  edge _ := badLocalPrimitiveChange

/-- The same original D(6) state-square failure rejects this finite native input before descent. -/
theorem negative_not_laws : ¬ negative.Laws := by
  intro law
  exact badMixed_not_compatible (law.edge ⟨.source, .target, ⟨⟨by constructor <;> rfl⟩, false⟩⟩)

end PolynomialCandidateNativeDescentGate
end SHIGURE.ConstrainedChanges

/-! The following assembly consumes the original finite data. The accepted
actual two-chart fixture above remains unchanged. -/

namespace SHIGURE.ConstrainedChanges
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent Opposite
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialRealizations
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- The actual coefficient action on every native theory-changing arrow. -/
def nativePolynomialPullback {X Y : Scheme.{u}} (f : Y ⟶ X) :
    TotalCategory (sheafPolynomialDiagramSemantics X) ⥤
      TotalCategory (sheafPolynomialDiagramSemantics Y) :=
  Pseudofunctor.CoGrothendieck.map
    (LocallyFreePolynomialModels.schemeCoefficientFamily.map f.op.toLoc)

/-- Fppf pullbacks detect complete native model arrows using their original quasi-coherent carriers. -/
theorem nativePolynomialHom_eq_of_fppf {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    {T : PolynomialTheory.{u}} {A B : LocallyFreePolynomialModels X T.obj}
    {H K : A ⟶ B}
    (localEq : ∀ r, H.pullback (cover.f r) = K.pullback (cover.f r)) : H = K := by
  apply LocallyFreePolynomialModels.Hom.ext
  funext s
  apply RealizationFamilies.quasiCoherentMap_eq_of_fppf cover
    (A.2.property.1 s).1.quasiCoherent (B.2.property.1 s).1.quasiCoherent
  intro r
  exact congrArg (fun h => h.onSort s) (localEq r)

/-- Total fppf faithfulness retains the independently known original theory equality, even for empty covers. -/
theorem nativePolynomialTotalHom_eq_of_fppf {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X)
    {A B : TotalCategory (sheafPolynomialDiagramSemantics X)} {H K : A ⟶ B}
    (baseEq : H.base = K.base)
    (localEq : ∀ r, (nativePolynomialPullback (cover.f r)).map H =
      (nativePolynomialPullback (cover.f r)).map K) : H = K := by
  rcases H with ⟨i, H⟩
  rcases K with ⟨j, K⟩
  cases baseEq
  have fiberEq : H = K := by
    apply nativePolynomialHom_eq_of_fppf cover
    intro r
    let χ := ((LocallyFreePolynomialModels.schemeCoefficientFamily.map
      (cover.f r).op.toLoc).naturality i.op.toLoc).hom.toNatTrans.app B.fiber
    have square := Pseudofunctor.CoGrothendieck.Hom.congr (localEq r)
    have same : H.pullback (cover.f r) ≫ χ = K.pullback (cover.f r) ≫ χ := by
      simpa only [eqToHom_refl, Category.comp_id] using square
    exact (cancel_mono χ).1 same
  cases fiberEq
  rfl

/-- Fixed-fiber maps make a whole total square from its original fiber square. -/
private theorem nativeTotalFixedSquare {B : Type*} [Category* B] (F : TheorySemantics B)
    {S T : B} {A A' : F.obj ⟨op S⟩} {B₀ B' : F.obj ⟨op T⟩}
    (i : S ⟶ T) (H : A ⟶ (F.map i.op.toLoc).toFunctor.obj B₀)
    (K : A' ⟶ (F.map i.op.toLoc).toFunctor.obj B') (a : A ⟶ A') (b : B₀ ⟶ B')
    (square : H ≫ (F.map i.op.toLoc).toFunctor.map b = a ≫ K) :
    (⟨i, H⟩ : (⟨S, A⟩ : TotalCategory F) ⟶ ⟨T, B₀⟩) ≫
        (Pseudofunctor.CoGrothendieck.ι F T).map b =
      (Pseudofunctor.CoGrothendieck.ι F S).map a ≫ (⟨i, K⟩ :
        (⟨S, A'⟩ : TotalCategory F) ⟶ ⟨T, B'⟩) := by
  apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by simp)
  simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
    Pseudofunctor.CoGrothendieck.ι, op_id, Quiver.Hom.id_toLoc,
    F.mapComp_id_left_inv_app, F.mapComp_id_right_inv_app,
    Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
    Category.assoc]
  rw [← (F.mapId ⟨op S⟩).inv.toNatTrans.naturality_assoc K]
  rw [(F.map i.op.toLoc).toFunctor.map_comp b
    ((F.mapId ⟨op T⟩).inv.toNatTrans.app B')]
  simp only [Category.assoc]
  rw [← (F.map i.op.toLoc).toFunctor.map_comp_assoc
    ((F.mapId ⟨op T⟩).inv.toNatTrans.app B')
    ((F.mapId ⟨op T⟩).hom.toNatTrans.app B')]
  simp only [Cat.Hom.inv_hom_id_toNatTrans_app]
  simp only [← Category.assoc]
  rw [square]
  simp only [Cat.Hom.id_map, Category.assoc,
    Cat.Hom.inv_hom_id_toNatTrans_app_assoc, eqToIso.inv, PrelaxFunctor.map₂_eqToHom,
    Cat.eqToHom_app, eqToHom_trans]
  rw [(F.map i.op.toLoc).toFunctor.map_id]
  exact congrArg (fun z => a ≫ K ≫ z) (CategoryTheory.Category.id_comp _)

/-- Equality transport has its original identity carrier value before specializing actual models. -/
private theorem nativeEqToHom_onSort_heq {X : Scheme.{u}} {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {A B : LocallyFreePolynomialModels X T} (h : A = B) (s : T.signature.SortType) :
    HEq ((eqToHom h : A ⟶ B).onSort s) (𝟙 (A.str.carrier s)) := by
  cases h
  rfl

/-- A functor equality's actual comparison changes no carrier map after a whole native Hom. -/
private theorem nativeFunctorTransportComp_onSort_heq
    {C : Type*} [Category* C] {X : Scheme.{u}} {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    (F G : C ⥤ LocallyFreePolynomialModels X T) (h : F = G)
    (e : F ≅ G) (readout : e = eqToIso h) (b : C)
    {A : LocallyFreePolynomialModels X T} (H : A ⟶ F.obj b) (s : T.signature.SortType) :
    HEq ((H ≫ e.hom.app b).onSort s) (H.onSort s) := by
  cases readout
  cases h
  exact heq_of_eq (congrArg (fun k : A ⟶ F.obj b => k.onSort s)
    (CategoryTheory.Category.comp_id H))

/-- An actual native total Hom has the original pulled state, before bounded model data is substituted. -/
private theorem nativePolynomialPullback_state_heq {X Y : Scheme.{u}} (f : Y ⟶ X)
    {A B : TotalCategory (sheafPolynomialDiagramSemantics X)} (H : A ⟶ B)
    (s : A.base.obj.signature.SortType) :
    HEq (((nativePolynomialPullback f).map H).fiber.onSort s)
      ((H.fiber.pullback f).onSort s) := by
  let F₀ := LocallyFreePolynomialModels.schemeCoefficientFamily.theoryPullback (op X) H.base ⋙
    LocallyFreePolynomialModels.schemeCoefficientFamily.coefficientChange f.op A.base
  let G₀ := LocallyFreePolynomialModels.schemeCoefficientFamily.coefficientChange f.op B.base ⋙
    LocallyFreePolynomialModels.schemeCoefficientFamily.theoryPullback (op Y) H.base
  let square : F₀ = G₀ := congrArg Cat.Hom.toFunctor
    (LocallyFreePolynomialModels.schemeRows.square f.op H.base.op)
  let χ : F₀ ≅ G₀ := LocallyFreePolynomialModels.schemeCoefficientFamily.interchange f.op H.base
  let H₀ : (LocallyFreePolynomialModels.schemeCoefficientFamily.coefficientChange f.op A.base).obj
      A.fiber ⟶ F₀.obj B.fiber :=
    (LocallyFreePolynomialModels.schemeCoefficientFamily.coefficientChange f.op A.base).map H.fiber
  have readout : χ = eqToIso square :=
    LocallyFreePolynomialModels.schemeCoefficientFamily_interchange f.op H.base
  exact nativeFunctorTransportComp_onSort_heq F₀ G₀ square χ readout B.fiber H₀ s

/-- The original bounded statement reads its state through the once-fixed unrestricted native Hom readout. -/
private theorem nativePolynomialPullback_state_onSort {X Y : Scheme.{u}} (f : Y ⟶ X)
    {S T : PolynomialTheory.{u}} {m : S.obj.signature.SortType → ℕ} {n : T.obj.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.obj.signature} {e : SheafPolynomialDegreeBounds T.obj.signature}
    (i : Interpretation S.obj T.obj) (A : SheafPolynomialModel X S.obj m d)
    (B : SheafPolynomialModel X T.obj n e) (H : SheafPolynomialChange i A B)
    (s : S.obj.signature.SortType) :
    ((nativePolynomialPullback f).map (boundedSheafPolynomialPrimitiveEdge (S := S) (T := T) i A B H)).fiber.onSort s =
      (Scheme.Modules.pullback f).map (H.onSort s) :=
  eq_of_heq (nativePolynomialPullback_state_heq f
    (boundedSheafPolynomialPrimitiveEdge (S := S) (T := T) i A B H) s)

/-- The actual native H, its original counits and scalar recovery determine a whole square in one native row. -/
private theorem nativeRowRecoverySquare {Y : Scheme.{u}}
    {U V : TotalCategory (sheafPolynomialDiagramSemantics Y)} (H : U ⟶ V)
    (A' : (sheafPolynomialDiagramSemantics Y).obj ⟨op U.base⟩)
    (B' : (sheafPolynomialDiagramSemantics Y).obj ⟨op V.base⟩)
    (K : A' ⟶ ((sheafPolynomialDiagramSemantics Y).map H.base.op.toLoc).toFunctor.obj B')
    (a : U.fiber ≅ A') (b : V.fiber ≅ B')
    (recovery : ∀ s, H.fiber.onSort s = a.hom.onSort s ≫ K.onSort s ≫
      (((sheafPolynomialDiagramSemantics Y).map H.base.op.toLoc).toFunctor.map b.inv).onSort s) :
    H ≫ ((Pseudofunctor.CoGrothendieck.ι (sheafPolynomialDiagramSemantics Y) V.base).mapIso b).hom =
      ((Pseudofunctor.CoGrothendieck.ι (sheafPolynomialDiagramSemantics Y) U.base).mapIso a).hom ≫
        (⟨H.base, K⟩ : (⟨U.base, A'⟩ : TotalCategory (sheafPolynomialDiagramSemantics Y)) ⟶ ⟨V.base, B'⟩) := by
  refine nativeTotalFixedSquare (sheafPolynomialDiagramSemantics Y) H.base
    H.fiber K a.hom b.hom ?_
  apply LocallyFreePolynomialModels.Hom.ext
  funext s
  have left :
      (H.fiber ≫
        ((sheafPolynomialDiagramSemantics Y).map H.base.op.toLoc).toFunctor.map b.hom).onSort s =
      H.fiber.onSort s ≫
        (((sheafPolynomialDiagramSemantics Y).map H.base.op.toLoc).toFunctor.map b.hom).onSort s := rfl
  have right : (a.hom ≫ K).onSort s = a.hom.onSort s ≫ K.onSort s := rfl
  have inverse :
      (((sheafPolynomialDiagramSemantics Y).map H.base.op.toLoc).toFunctor.map b.inv).onSort s ≫
        (((sheafPolynomialDiagramSemantics Y).map H.base.op.toLoc).toFunctor.map b.hom).onSort s = 𝟙 _ :=
    congrArg (fun k :
      ((sheafPolynomialDiagramSemantics Y).map H.base.op.toLoc).toFunctor.obj B' ⟶
        ((sheafPolynomialDiagramSemantics Y).map H.base.op.toLoc).toFunctor.obj B' => k.onSort s)
      ((((sheafPolynomialDiagramSemantics Y).map H.base.op.toLoc).toFunctor.mapIso b).inv_hom_id)
  have cancel :
      (a.hom.onSort s ≫ K.onSort s ≫
        (((sheafPolynomialDiagramSemantics Y).map H.base.op.toLoc).toFunctor.map b.inv).onSort s) ≫
      (((sheafPolynomialDiagramSemantics Y).map H.base.op.toLoc).toFunctor.map b.hom).onSort s =
        a.hom.onSort s ≫ K.onSort s := by
    calc
      _ = a.hom.onSort s ≫ ((K.onSort s ≫
          (((sheafPolynomialDiagramSemantics Y).map H.base.op.toLoc).toFunctor.map b.inv).onSort s) ≫
        (((sheafPolynomialDiagramSemantics Y).map H.base.op.toLoc).toFunctor.map b.hom).onSort s) :=
          CategoryTheory.Category.assoc _ _ _
      _ = a.hom.onSort s ≫ K.onSort s ≫
          ((((sheafPolynomialDiagramSemantics Y).map H.base.op.toLoc).toFunctor.map b.inv).onSort s ≫
            (((sheafPolynomialDiagramSemantics Y).map H.base.op.toLoc).toFunctor.map b.hom).onSort s) :=
        congrArg (fun z => a.hom.onSort s ≫ z) (CategoryTheory.Category.assoc _ _ _)
      _ = a.hom.onSort s ≫ K.onSort s ≫ 𝟙 _ :=
        congrArg (fun z => a.hom.onSort s ≫ K.onSort s ≫ z) inverse
      _ = _ := congrArg (fun z => a.hom.onSort s ≫ z) (CategoryTheory.Category.comp_id (K.onSort s))
  exact left.trans ((congrArg (fun z => z ≫
    (((sheafPolynomialDiagramSemantics Y).map H.base.op.toLoc).toFunctor.map b.hom).onSort s)
      (recovery s)).trans (cancel.trans right.symm))

/-- Raw carrier recovery produces the whole square in the actual native row, preserving its original objects and witnesses. -/
private theorem nativeTotalRecoverySquare {X Y : Scheme.{u}} (f : Y ⟶ X)
    {A B : TotalCategory (sheafPolynomialDiagramSemantics X)} (H : A ⟶ B)
    (A' : (sheafPolynomialDiagramSemantics Y).obj ⟨op A.base⟩)
    (B' : (sheafPolynomialDiagramSemantics Y).obj ⟨op B.base⟩)
    (K : A' ⟶ ((sheafPolynomialDiagramSemantics Y).map H.base.op.toLoc).toFunctor.obj B')
    (a : ((nativePolynomialPullback f).obj A).fiber ≅ A')
    (b : ((nativePolynomialPullback f).obj B).fiber ≅ B')
    (recovery : ∀ s, ((nativePolynomialPullback f).map H).fiber.onSort s =
      a.hom.onSort s ≫ K.onSort s ≫
        (((sheafPolynomialDiagramSemantics Y).map H.base.op.toLoc).toFunctor.map b.inv).onSort s) :
    (nativePolynomialPullback f).map H ≫
        ((Pseudofunctor.CoGrothendieck.ι (sheafPolynomialDiagramSemantics Y) B.base).mapIso b).hom =
      ((Pseudofunctor.CoGrothendieck.ι (sheafPolynomialDiagramSemantics Y) A.base).mapIso a).hom ≫
        (⟨H.base, K⟩ : (⟨A.base, A'⟩ : TotalCategory (sheafPolynomialDiagramSemantics Y)) ⟶ ⟨B.base, B'⟩) :=
  nativeRowRecoverySquare
    (U := (nativePolynomialPullback f).obj A) (V := (nativePolynomialPullback f).obj B)
    ((nativePolynomialPullback f).map H) A' B' K a b recovery

section NativeBoundedRecoveryInputs
variable {X Y : Scheme.{u}} (f : Y ⟶ X)
    {S T : PolynomialTheory.{u}} {m : S.obj.signature.SortType → ℕ}
    {n : T.obj.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.obj.signature} {e : SheafPolynomialDegreeBounds T.obj.signature}
    (i : Interpretation S.obj T.obj)
    (A : SheafPolynomialModel X S.obj m d) (B : SheafPolynomialModel X T.obj n e)
    (A' : SheafPolynomialModel Y S.obj m d) (B' : SheafPolynomialModel Y T.obj n e)
    (H : SheafPolynomialChange i A B) (K : SheafPolynomialChange i A' B')
    (a : (LocallyFreePolynomialModels.ofBounded A).pullback f ≅ LocallyFreePolynomialModels.ofBounded A')
    (b : (LocallyFreePolynomialModels.ofBounded B).pullback f ≅ LocallyFreePolynomialModels.ofBounded B')
    (recovery : ∀ s, (Scheme.Modules.pullback f).map (H.onSort s) =
      a.hom.onSort s ≫ K.onSort s ≫ b.inv.onSort (i.onSort s))

/-- The original source counit with the precise native row object and witness. -/
private def nativeBoundedEndpointARow :
    ((nativePolynomialPullback f).obj
      (⟨S, LocallyFreePolynomialModels.ofBounded A⟩ : TotalCategory (sheafPolynomialDiagramSemantics X))).fiber ≅
      (show (sheafPolynomialDiagramSemantics Y).obj ⟨op S⟩ from LocallyFreePolynomialModels.ofBounded A') := a

/-- The original target counit with the precise native row object and witness. -/
private def nativeBoundedEndpointBRow :
    ((nativePolynomialPullback f).obj
      (⟨T, LocallyFreePolynomialModels.ofBounded B⟩ : TotalCategory (sheafPolynomialDiagramSemantics X))).fiber ≅
      (show (sheafPolynomialDiagramSemantics Y).obj ⟨op T⟩ from LocallyFreePolynomialModels.ofBounded B') := b

/-- The original D2 change with the precise native row interpretation type. -/
private def nativeBoundedStateRow :
    (show (sheafPolynomialDiagramSemantics Y).obj ⟨op S⟩ from LocallyFreePolynomialModels.ofBounded A') ⟶
      ((sheafPolynomialDiagramSemantics Y).map
        (ObjectProperty.homMk (Theory.ofInterpretation i) : S ⟶ T).op.toLoc).toFunctor.obj
          (show (sheafPolynomialDiagramSemantics Y).obj ⟨op T⟩ from LocallyFreePolynomialModels.ofBounded B') :=
  LocallyFreePolynomialModels.boundedChangeHomEquiv i A' B' K

/-- Interpretation pullback reads the original target inverse at the original interpreted sort. -/
private theorem nativeBoundedTargetReadout (s : S.obj.signature.SortType) :
    (((sheafPolynomialDiagramSemantics Y).map
      (ObjectProperty.homMk (Theory.ofInterpretation i) : S ⟶ T).op.toLoc).toFunctor.map b.inv).onSort s =
    b.inv.onSort (i.onSort s) :=
  LocallyFreePolynomialModels.interpretationPullbackFunctor_map_onSort
    (X := Y) (S := S.obj) (T := T.obj) i b.inv s

/-- The existing D2 classifier retains every original state component. -/
private theorem nativeBoundedStateReadout (s : S.obj.signature.SortType) :
    (LocallyFreePolynomialModels.boundedChangeHomEquiv i A' B' K).onSort s = K.onSort s :=
  congrFun (LocallyFreePolynomialModels.boundedChangeHomEquiv_onSort i A' B' K) s

/-- The original scalar recovery and the two native readouts give the actual row recovery. -/
private theorem nativeBoundedRawRecovery
    (recovery : ∀ s, (Scheme.Modules.pullback f).map (H.onSort s) =
      a.hom.onSort s ≫ K.onSort s ≫ b.inv.onSort (i.onSort s))
    (s : S.obj.signature.SortType) :
    ((nativePolynomialPullback f).map
      (boundedSheafPolynomialPrimitiveEdge (S := S) (T := T) i A B H)).fiber.onSort s =
      a.hom.onSort s ≫ (LocallyFreePolynomialModels.boundedChangeHomEquiv i A' B' K).onSort s ≫
        (((sheafPolynomialDiagramSemantics Y).map
          (ObjectProperty.homMk (Theory.ofInterpretation i) : S ⟶ T).op.toLoc).toFunctor.map b.inv).onSort s :=
  (nativePolynomialPullback_state_onSort f (S := S) (T := T) i A B H s).trans
    ((recovery s).trans (congrArg₂ (fun x y => a.hom.onSort s ≫ x ≫ y)
      (nativeBoundedStateReadout (i := i) (A' := A') (B' := B') (K := K) s).symm
      (nativeBoundedTargetReadout (f := f) (i := i) (B := B) (B' := B') (b := b) s).symm))

end NativeBoundedRecoveryInputs

/-- Original pulled sheaf maps and counits supply the actual whole native generator square. -/
private theorem nativeBoundedRecoverySquare {X Y : Scheme.{u}} (f : Y ⟶ X)
    {S T : PolynomialTheory.{u}} {m : S.obj.signature.SortType → ℕ}
    {n : T.obj.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.obj.signature} {e : SheafPolynomialDegreeBounds T.obj.signature}
    (i : Interpretation S.obj T.obj)
    (A : SheafPolynomialModel X S.obj m d) (B : SheafPolynomialModel X T.obj n e)
    (A' : SheafPolynomialModel Y S.obj m d) (B' : SheafPolynomialModel Y T.obj n e)
    (H : SheafPolynomialChange i A B) (K : SheafPolynomialChange i A' B')
    (a : (LocallyFreePolynomialModels.ofBounded A).pullback f ≅ LocallyFreePolynomialModels.ofBounded A')
    (b : (LocallyFreePolynomialModels.ofBounded B).pullback f ≅ LocallyFreePolynomialModels.ofBounded B')
    (recovery : ∀ s, (Scheme.Modules.pullback f).map (H.onSort s) =
      a.hom.onSort s ≫ K.onSort s ≫ b.inv.onSort (i.onSort s)) :
    (fun {p : Prop} (_ : p) => p) (
      nativeTotalRecoverySquare f
          (boundedSheafPolynomialPrimitiveEdge (S := S) (T := T) i A B H)
          (LocallyFreePolynomialModels.ofBounded A') (LocallyFreePolynomialModels.ofBounded B')
          (nativeBoundedStateRow (i := i) (A' := A') (B' := B') (K := K))
          (nativeBoundedEndpointARow (f := f) (A := A) (A' := A') (a := a))
          (nativeBoundedEndpointBRow (f := f) (B := B) (B' := B') (b := b))
          (fun s => nativeBoundedRawRecovery (f := f) (i := i) (A := A) (B := B)
            (A' := A') (B' := B') (H := H) (K := K) (a := a) (b := b) (recovery := recovery) s)) :=
  nativeTotalRecoverySquare f
    (boundedSheafPolynomialPrimitiveEdge (S := S) (T := T) i A B H)
    (LocallyFreePolynomialModels.ofBounded A') (LocallyFreePolynomialModels.ofBounded B')
    (nativeBoundedStateRow (i := i) (A' := A') (B' := B') (K := K))
    (nativeBoundedEndpointARow (f := f) (A := A) (A' := A') (a := a))
    (nativeBoundedEndpointBRow (f := f) (B := B) (B' := B') (b := b))
    (fun s => nativeBoundedRawRecovery (f := f) (i := i) (A := A) (B := B)
      (A' := A') (B' := B') (H := H) (K := K) (a := a) (b := b) (recovery := recovery) s)

/-- Forgetting the bound and the model pullback equality retain the entire original counit hom component. -/
private theorem nativeBoundedPullbackCounit_hom_onSort {X Y : Scheme.{u}}
    {T : PolynomialTheory.{u}} {n : T.obj.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds T.obj.signature} (f : Y ⟶ X)
    (A : SheafPolynomialModel X T.obj n d) (B : SheafPolynomialModel Y T.obj n d)
    (c : A.pullback f ≅ B) (s : T.obj.signature.SortType) :
    ((eqToIso (LocallyFreePolynomialModels.pullback_ofBounded (T := T.obj) f A) ≪≫
      (LocallyFreePolynomialModels.boundedEmbedding (X := Y) (T := T.obj) n d).mapIso c).hom).onSort s =
        c.hom.onSort s := by
  simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom,
    LocallyFreePolynomialModels.boundedEmbedding, LocallyFreePolynomialModels.boundedHomEquiv_onSort,
    eqToHom_refl, Category.id_comp]

/-- The same original counit inverse retains its full carrier map under the native model transport. -/
private theorem nativeBoundedPullbackCounit_inv_onSort {X Y : Scheme.{u}}
    {T : PolynomialTheory.{u}} {n : T.obj.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds T.obj.signature} (f : Y ⟶ X)
    (A : SheafPolynomialModel X T.obj n d) (B : SheafPolynomialModel Y T.obj n d)
    (c : A.pullback f ≅ B) (s : T.obj.signature.SortType) :
    ((eqToIso (LocallyFreePolynomialModels.pullback_ofBounded (T := T.obj) f A) ≪≫
      (LocallyFreePolynomialModels.boundedEmbedding (X := Y) (T := T.obj) n d).mapIso c).inv).onSort s =
        c.inv.onSort s := by
  simp only [Iso.trans_inv, eqToIso.inv, Functor.mapIso_inv,
    LocallyFreePolynomialModels.boundedEmbedding, LocallyFreePolynomialModels.boundedHomEquiv_onSort,
    eqToHom_refl, Category.comp_id]

/-- An original native Hom's carrier map is independent of the two empty-vocabulary proof witnesses. -/
private theorem nativeHom_onSort_proofArgs {X : Scheme.{u}} {T : Theory.{u}}
    (sourceRel : IsEmpty T.signature.Rel) (sourcePartial : IsEmpty T.signature.Partial)
    (targetRel : IsEmpty T.signature.Rel) (targetPartial : IsEmpty T.signature.Partial)
    {A B : @LocallyFreePolynomialModels X T sourceRel sourcePartial}
    (H : @LocallyFreePolynomialModels.Hom X T sourceRel sourcePartial A B)
    (s : T.signature.SortType) :
    @LocallyFreePolynomialModels.Hom.onSort X T sourceRel sourcePartial A B H s =
      @LocallyFreePolynomialModels.Hom.onSort X T targetRel targetPartial A B H s := by
  have sameRel : sourceRel = targetRel := Subsingleton.elim _ _
  have samePartial : sourcePartial = targetPartial := Subsingleton.elim _ _
  cases sameRel
  cases samePartial
  rfl

/-- The original whole local Hom is retained, using its original base equality before the accepted scalar recovery API. -/
private theorem nativeWholeRecoverySquare {X Y : Scheme.{u}} (f : Y ⟶ X)
    {A B : TotalCategory (sheafPolynomialDiagramSemantics X)} (H : A ⟶ B)
    (A' : (sheafPolynomialDiagramSemantics Y).obj ⟨op A.base⟩)
    (B' : (sheafPolynomialDiagramSemantics Y).obj ⟨op B.base⟩)
    (K : (⟨A.base, A'⟩ : TotalCategory (sheafPolynomialDiagramSemantics Y)) ⟶ ⟨B.base, B'⟩)
    (sameBase : K.base = H.base)
    (a : ((nativePolynomialPullback f).obj A).fiber ≅ A')
    (b : ((nativePolynomialPullback f).obj B).fiber ≅ B')
    (recovery : ∀ s, HEq (((nativePolynomialPullback f).map H).fiber.onSort s)
      (a.hom.onSort s ≫ K.fiber.onSort s ≫
        (((sheafPolynomialDiagramSemantics Y).map K.base.op.toLoc).toFunctor.map b.inv).onSort s)) :
    (nativePolynomialPullback f).map H ≫
        ((Pseudofunctor.CoGrothendieck.ι (sheafPolynomialDiagramSemantics Y) B.base).mapIso b).hom =
      ((Pseudofunctor.CoGrothendieck.ι (sheafPolynomialDiagramSemantics Y) A.base).mapIso a).hom ≫ K := by
  rcases K with ⟨base, state⟩
  dsimp only at sameBase
  subst base
  exact nativeTotalRecoverySquare f H A' B' state a b (fun s => eq_of_heq (recovery s))

/-- Original whole local vertices compare with actual source and target objects in the same native row. -/
private theorem nativeWholeObjectsRecoverySquare {Y : Scheme.{u}}
    {U V : TotalCategory (sheafPolynomialDiagramSemantics Y)} (H : U ⟶ V)
    (C D : TotalCategory (sheafPolynomialDiagramSemantics Y))
    (sourceBase : C.base = U.base) (targetBase : D.base = V.base) :
    (match C, D, sourceBase, targetBase with
    | ⟨_, c⟩, ⟨_, d⟩, rfl, rfl =>
      ∀ (K : (⟨U.base, c⟩ : TotalCategory (sheafPolynomialDiagramSemantics Y)) ⟶ ⟨V.base, d⟩)
        (_sameBase : K.base = H.base) (a : U.fiber ≅ c) (b : V.fiber ≅ d)
        (_recovery : ∀ s, HEq (H.fiber.onSort s)
          (a.hom.onSort s ≫ K.fiber.onSort s ≫
            (((sheafPolynomialDiagramSemantics Y).map K.base.op.toLoc).toFunctor.map b.inv).onSort s)),
        H ≫ ((Pseudofunctor.CoGrothendieck.ι (sheafPolynomialDiagramSemantics Y) V.base).mapIso b).hom =
          ((Pseudofunctor.CoGrothendieck.ι (sheafPolynomialDiagramSemantics Y) U.base).mapIso a).hom ≫ K) := by
  rcases C with ⟨cBase, cFiber⟩
  rcases D with ⟨dBase, dFiber⟩
  dsimp only at sourceBase targetBase
  subst cBase
  subst dBase
  intro K sameBase a b recovery
  rcases K with ⟨base, state⟩
  dsimp only at sameBase
  subst base
  exact nativeRowRecoverySquare H cFiber dFiber state a b (fun s => eq_of_heq (recovery s))

/-- Original theory isomorphisms and original sheaf endpoint maps assemble an actual whole native endpoint. -/
def nativePolynomialEndpointIso {X : Scheme.{u}} {S T : PolynomialTheory.{u}}
    {m : S.obj.signature.SortType → ℕ} {n : T.obj.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.obj.signature} {e : SheafPolynomialDegreeBounds T.obj.signature}
    (α : S ≅ T) (a : Interpretation S.obj T.obj)
    (ha : (ObjectProperty.homMk (Theory.ofInterpretation a) : S ⟶ T) = α.hom)
    (A : SheafPolynomialModel X S.obj m d) (B : SheafPolynomialModel X T.obj n e)
    (c : SheafPolynomialEndpointIso a A B) :
    TotalEndpointIso (sheafPolynomialDiagramSemantics X)
      ⟨S, LocallyFreePolynomialModels.ofBounded A⟩ ⟨T, LocallyFreePolynomialModels.ofBounded B⟩ where
  theoryIso := α
  stateIso := LocallyFreePolynomialModels.Hom.isoOfCarrierIso
      (LocallyFreePolynomialModels.boundedChangeHomEquiv a A B c.toChange)
      c.onSort (fun _ => rfl) ≪≫
    eqToIso (congrArg (fun i : S ⟶ T =>
      ((sheafPolynomialDiagramSemantics X).map i.op.toLoc).toFunctor.obj
        (LocallyFreePolynomialModels.ofBounded B)) ha)

/-- The native comparison retains its original theory isomorphism once, including its inverse. -/
theorem nativePolynomialEndpointIso_theory {X : Scheme.{u}} {S T : PolynomialTheory.{u}}
    {m : S.obj.signature.SortType → ℕ} {n : T.obj.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.obj.signature} {e : SheafPolynomialDegreeBounds T.obj.signature}
    (α : S ≅ T) (a : Interpretation S.obj T.obj)
    (ha : (ObjectProperty.homMk (Theory.ofInterpretation a) : S ⟶ T) = α.hom)
    (A : SheafPolynomialModel X S.obj m d) (B : SheafPolynomialModel X T.obj n e)
    (c : SheafPolynomialEndpointIso a A B) :
    (nativePolynomialEndpointIso α a ha A B c).theoryIso = α := rfl

/-- Original global theory indices and all local whole comparisons jointly determine a whole diagram comparison. -/
theorem nativePolynomialDiagramIso_eq_of_fppf {J : Type*} [Category* J]
    {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    {F G : J ⥤ TotalCategory (sheafPolynomialDiagramSemantics X)} {c d : F ≅ G}
    (theoryEq : ∀ a, (c.hom.app a).base = (d.hom.app a).base)
    (localEq : ∀ r, Functor.isoWhiskerRight c (nativePolynomialPullback (cover.f r)) =
      Functor.isoWhiskerRight d (nativePolynomialPullback (cover.f r))) : c = d := by
  apply Iso.ext
  apply NatTrans.ext
  funext a
  apply nativePolynomialTotalHom_eq_of_fppf cover (theoryEq a)
  intro r
  exact congrArg (fun e => e.hom.app a) (localEq r)

namespace PolynomialCandidateLocalDiagram
variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {X : Scheme.{u}} {cover : FppfCover.{u,v} X} (D : PolynomialCandidateLocalDiagram P cover)

/-- The original generated model counit, retaining both native directions before total inclusion. -/
def nativeFiberRecovery (r : cover.I₀) (a : P.shape.Vertex) :
    ((nativePolynomialPullback (cover.f r)).obj (D.globalVertex a)).fiber ≅
      (D.localVertex r a).fiber :=
  eqToIso (LocallyFreePolynomialModels.pullback_ofBounded (T := (polynomialCandidateVertexTheory P a).obj) (cover.f r) (D.descendedModel a)) ≪≫
    (LocallyFreePolynomialModels.boundedEmbedding (X := cover.X r) (T := (polynomialCandidateVertexTheory P a).obj)
      (P.rank a) (P.degree a).toSheaf).mapIso
      (polynomialDescendedLocalModelIso (P.equation a) (P.rank a) (P.degree a).toSheaf
        cover (D.vertex a) r)

/-- The actual C2 counit at each shared vertex, included once in the original native total row. -/
def nativeVertexRecovery (r : cover.I₀) (a : P.shape.Vertex) :
    (nativePolynomialPullback (cover.f r)).obj (D.globalVertex a) ≅ D.localVertex r a :=
  (sheafPolynomialFixedInclusion (cover.X r) (polynomialCandidateVertexTheory P a)).mapIso
    (X := ((nativePolynomialPullback (cover.f r)).obj (D.globalVertex a)).fiber)
    (Y := (D.localVertex r a).fiber) (D.nativeFiberRecovery r a)

/-- The global path action uses the same generated endpoint at every occurrence of each vertex. -/
def descendedPaths (law : D.Laws) := Paths.lift (D.descendedEdges law)

/-- Reading the base of every original path retains precisely its composed original interpretation. -/
theorem descendedPaths_base (law : D.Laws) {a b : P.shape.Vertex} (p : Quiver.Path a b) :
    ((D.descendedPaths law).map p).base = ObjectProperty.homMk
      (Theory.ofInterpretation (diagramPathInterpretation P.shape P.theory P.interpretation p)) := by
  induction p with
  | nil => rfl
  | @cons b c p e ih =>
    change (((D.descendedPaths law).map p) ≫ ((D.descendedEdges law).map e)).base = _
    rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, ih]
    rfl

/-- The original relationTyping field supplies global theory equality without extracting labels from a cover. -/
theorem descendedPaths_relation_base (law : D.Laws) (r : P.shape.RelationName) :
    ((D.descendedPaths law).map (P.shape.left r)).base =
      ((D.descendedPaths law).map (P.shape.right r)).base := by
  rw [D.descendedPaths_base law, D.descendedPaths_base law]
  apply ObjectProperty.hom_ext
  exact (Theory.ofInterpretation_eq_iff _ _).2 (P.relationTyping r)

/-- Every possible original native state on the generated endpoints is classified by the existing D2 all-Hom equivalence. -/
def descendedGeneratorStateEquiv (e : P.shape.Edge) :
    SheafPolynomialChange (P.interpretation e) (D.descendedModel e.1) (D.descendedModel e.2.1) ≃
      LocallyFreePolynomialModels.Hom (X := X) (T := P.theory e.1)
        (LocallyFreePolynomialModels.ofBounded (D.descendedModel e.1))
        ((LocallyFreePolynomialModels.ofBounded (D.descendedModel e.2.1)).interpretationPullback
          (P.interpretation e)) :=
  LocallyFreePolynomialModels.boundedChangeHomEquiv (P.interpretation e)
    (D.descendedModel e.1) (D.descendedModel e.2.1)

/-- The whole original H is recovered, including every primitive graph proof. -/
theorem descendedGeneratorStateEquiv_left (e : P.shape.Edge)
    (H : SheafPolynomialChange (P.interpretation e) (D.descendedModel e.1) (D.descendedModel e.2.1)) :
    (D.descendedGeneratorStateEquiv e).symm (D.descendedGeneratorStateEquiv e H) = H :=
  (D.descendedGeneratorStateEquiv e).symm_apply_apply H

/-- Every independent actual native state is recovered in the opposite direction. -/
theorem descendedGeneratorStateEquiv_right (e : P.shape.Edge)
    (H : LocallyFreePolynomialModels.Hom (X := X) (T := P.theory e.1)
      (LocallyFreePolynomialModels.ofBounded (D.descendedModel e.1))
      ((LocallyFreePolynomialModels.ofBounded (D.descendedModel e.2.1)).interpretationPullback (P.interpretation e))) :
    D.descendedGeneratorStateEquiv e ((D.descendedGeneratorStateEquiv e).symm H) = H :=
  (D.descendedGeneratorStateEquiv e).apply_symm_apply H

/-- The original local recovery determines a whole generated-endpoint mixed H uniquely. -/
theorem descendedChange_unique (law : D.Laws) (e : P.shape.Edge)
    (H : SheafPolynomialChange (P.interpretation e) (D.descendedModel e.1) (D.descendedModel e.2.1))
    (recovers : ∀ r s, (Scheme.Modules.pullback (cover.f r)).map (H.onSort s) =
      (polynomialMixedNormalizedLocalChange (P.equation e.1) (P.equation e.2.1)
        (P.rank e.1) (P.rank e.2.1) (P.degree e.1).toSheaf (P.degree e.2.1).toSheaf
        cover (D.vertex e.1) (D.vertex e.2.1) (P.interpretation e) (D.edge e) r).onSort s) :
    H = D.descendedChange law e :=
  polynomialMixedDescendedChange_unique (P.equation e.1) (P.equation e.2.1)
    (P.rank e.1) (P.rank e.2.1) (P.degree e.1).toSheaf (P.degree e.2.1).toSheaf
    cover (D.vertex e.1) (D.vertex e.2.1) (P.interpretation e) (D.edge e) (law.edge e) H recovers

/-- The actual native pullback reads the original generated H through explicit native and D2 component equalities. -/
private theorem nativeGeneratorPulledState (law : D.Laws) (e : P.shape.Edge) (r : cover.I₀)
    (s : (D.globalVertex e.1).base.obj.signature.SortType) :
    ((nativePolynomialPullback (cover.f r)).map ((D.descendedEdges law).map e.2.2)).fiber.onSort s =
      (Scheme.Modules.pullback (cover.f r)).map ((D.descendedChange law e).onSort s) := by
  have state : ((D.descendedEdges law).map e.2.2).fiber.onSort s =
      (D.descendedChange law e).onSort s := rfl
  exact (eq_of_heq (nativePolynomialPullback_state_heq (cover.f r)
    ((D.descendedEdges law).map e.2.2) s)).trans
      ((LocallyFreePolynomialModels.Hom.pullback_onSort (cover.f r)
        ((D.descendedEdges law).map e.2.2).fiber s).trans
          (congrArg (fun h => (Scheme.Modules.pullback (cover.f r)).map h) state))

/-- The original local recovery of every generated H, kept as the exact scalar condition of the native whole-H API. -/
private theorem nativeGeneratorScalarRecovery (law : D.Laws) (e : P.shape.Edge) (r : cover.I₀)
    (s : (D.globalVertex e.1).base.obj.signature.SortType) :
    HEq (((nativePolynomialPullback (cover.f r)).map ((D.descendedEdges law).map e.2.2)).fiber.onSort s)
      ((D.nativeFiberRecovery r e.1).hom.onSort s ≫
        ((D.localEdges r).map e.2.2).fiber.onSort s ≫
        (((sheafPolynomialDiagramSemantics (cover.X r)).map
          ((D.localEdges r).map e.2.2).base.op.toLoc).toFunctor.map
            (D.nativeFiberRecovery r e.2.1).inv).onSort s) := by
  apply heq_of_eq
  have pulled := D.nativeGeneratorPulledState law e r s
  have state : ((D.localEdges r).map e.2.2).fiber.onSort s = (D.edge e r).onSort s := rfl
  have target :
      (((sheafPolynomialDiagramSemantics (cover.X r)).map
        ((D.localEdges r).map e.2.2).base.op.toLoc).toFunctor.map
          (D.nativeFiberRecovery r e.2.1).inv).onSort s =
        (D.nativeFiberRecovery r e.2.1).inv.onSort ((P.interpretation e).onSort s) :=
    (nativeBoundedTargetReadout (X := X) (Y := cover.X r) (f := cover.f r)
      (S := polynomialCandidateVertexTheory P e.1) (T := polynomialCandidateVertexTheory P e.2.1)
      (n := P.rank e.2.1) (e := (P.degree e.2.1).toSheaf) (i := P.interpretation e)
      (B := D.descendedModel e.2.1) (B' := (D.vertex e.2.1).obj r)
      (b := D.nativeFiberRecovery r e.2.1) s).trans
        (nativeHom_onSort_proofArgs (X := cover.X r) (T := (polynomialCandidateVertexTheory P e.2.1).obj)
          (show IsEmpty (polynomialCandidateVertexTheory P e.2.1).obj.signature.Rel from inferInstance)
          (show IsEmpty (polynomialCandidateVertexTheory P e.2.1).obj.signature.Partial from inferInstance)
          (P.relationEmpty e.2.1) (P.partialEmpty e.2.1)
          (D.nativeFiberRecovery r e.2.1).inv ((P.interpretation e).onSort s))
  have sourceReadout :
      (D.nativeFiberRecovery r e.1).hom.onSort s =
        (polynomialDescendedLocalModelIso (P.equation e.1) (P.rank e.1) (P.degree e.1).toSheaf
          cover (D.vertex e.1) r).hom.onSort s := by
    unfold nativeFiberRecovery
    exact nativeBoundedPullbackCounit_hom_onSort
      (T := polynomialCandidateVertexTheory P e.1) (n := P.rank e.1) (d := (P.degree e.1).toSheaf)
      (cover.f r) (D.descendedModel e.1) ((D.vertex e.1).obj r)
      (polynomialDescendedLocalModelIso (P.equation e.1) (P.rank e.1) (P.degree e.1).toSheaf
        cover (D.vertex e.1) r) s
  have targetReadout :
      (D.nativeFiberRecovery r e.2.1).inv.onSort ((P.interpretation e).onSort s) =
        (polynomialDescendedLocalModelIso (P.equation e.2.1) (P.rank e.2.1) (P.degree e.2.1).toSheaf
          cover (D.vertex e.2.1) r).inv.onSort ((P.interpretation e).onSort s) := by
    unfold nativeFiberRecovery
    exact nativeBoundedPullbackCounit_inv_onSort
      (T := polynomialCandidateVertexTheory P e.2.1) (n := P.rank e.2.1) (d := (P.degree e.2.1).toSheaf)
      (cover.f r) (D.descendedModel e.2.1) ((D.vertex e.2.1).obj r)
      (polynomialDescendedLocalModelIso (P.equation e.2.1) (P.rank e.2.1) (P.degree e.2.1).toSheaf
        cover (D.vertex e.2.1) r) ((P.interpretation e).onSort s)
  rw [pulled, state, target, D.descendedChange_recovers law e r s,
    polynomialMixedNormalizedLocalChange_onSort]
  rw [sourceReadout, targetReadout, polynomialDescendedLocalModelIso_onSort,
    polynomialDescendedLocalModelIso_inv_onSort]

/-- The original C2 counit supplies each complete native generator recovery square. -/
theorem nativeGeneratorRecovery (law : D.Laws) (e : P.shape.Edge) (r : cover.I₀) :
    (nativePolynomialPullback (cover.f r)).map ((D.descendedEdges law).map e.2.2) ≫
        (D.nativeVertexRecovery r e.2.1).hom =
      (D.nativeVertexRecovery r e.1).hom ≫ (D.localEdges r).map e.2.2 := by
  let F := sheafPolynomialDiagramSemantics (cover.X r)
  let S := polynomialCandidateVertexTheory P e.1
  let T := polynomialCandidateVertexTheory P e.2.1
  let B' := (D.localVertex r e.2.1).fiber
  let i : S ⟶ T := ObjectProperty.homMk (Theory.ofInterpretation (P.interpretation e))
  let H := ((nativePolynomialPullback (cover.f r)).map ((D.descendedEdges law).map e.2.2)).fiber
  let K := ((D.localEdges r).map e.2.2).fiber
  let aIso := D.nativeFiberRecovery r e.1
  let bIso := D.nativeFiberRecovery r e.2.1
  let a := aIso.hom
  let b := bIso.hom
  simp only [nativeVertexRecovery, sheafPolynomialFixedInclusion, Functor.mapIso_hom]
  apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by
    change i ≫ 𝟙 T = 𝟙 S ≫ i
    simp only [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp])
  have square : H ≫ (F.map i.op.toLoc).toFunctor.map b = a ≫ K := by
    have recovery (s : S.obj.signature.SortType) :
        H.onSort s = a.onSort s ≫ K.onSort s ≫
          ((F.map i.op.toLoc).toFunctor.map bIso.inv).onSort s :=
      eq_of_heq (D.nativeGeneratorScalarRecovery law e r s)
    apply LocallyFreePolynomialModels.Hom.ext
    funext s
    have left :
        (H ≫
          (F.map i.op.toLoc).toFunctor.map b).onSort s =
        H.onSort s ≫
          ((F.map i.op.toLoc).toFunctor.map b).onSort s := rfl
    have right : (a ≫ K).onSort s = a.onSort s ≫ K.onSort s := rfl
    have inverse :
        ((F.map i.op.toLoc).toFunctor.map bIso.inv).onSort s ≫
          ((F.map i.op.toLoc).toFunctor.map b).onSort s = 𝟙 _ :=
      congrArg (fun k :
        (F.map i.op.toLoc).toFunctor.obj B' ⟶
          (F.map i.op.toLoc).toFunctor.obj B' => k.onSort s)
        (((F.map i.op.toLoc).toFunctor.mapIso bIso).inv_hom_id)
    have cancel :
        (a.onSort s ≫ K.onSort s ≫
          ((F.map i.op.toLoc).toFunctor.map bIso.inv).onSort s) ≫
        ((F.map i.op.toLoc).toFunctor.map b).onSort s =
          a.onSort s ≫ K.onSort s := by
      calc
        _ = a.onSort s ≫ ((K.onSort s ≫
            ((F.map i.op.toLoc).toFunctor.map bIso.inv).onSort s) ≫
          ((F.map i.op.toLoc).toFunctor.map b).onSort s) :=
            CategoryTheory.Category.assoc _ _ _
        _ = a.onSort s ≫ K.onSort s ≫
            (((F.map i.op.toLoc).toFunctor.map bIso.inv).onSort s ≫
              ((F.map i.op.toLoc).toFunctor.map b).onSort s) :=
          congrArg (fun z => a.onSort s ≫ z) (CategoryTheory.Category.assoc _ _ _)
        _ = a.onSort s ≫ K.onSort s ≫ 𝟙 _ :=
          congrArg (fun z => a.onSort s ≫ K.onSort s ≫ z) inverse
        _ = _ := congrArg (fun z => a.onSort s ≫ z) (CategoryTheory.Category.comp_id (K.onSort s))
    exact left.trans ((congrArg (fun z => z ≫
      ((F.map i.op.toLoc).toFunctor.map b).onSort s)
        (recovery s)).trans (cancel.trans right.symm))
  have pulledBase :
      ((nativePolynomialPullback (cover.f r)).map ((D.descendedEdges law).map e.2.2)).base = i := rfl
  have localBase : ((D.localEdges r).map e.2.2).base = i := rfl
  simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
    Pseudofunctor.CoGrothendieck.ι, pulledBase, localBase, op_id, Quiver.Hom.id_toLoc,
    F.mapComp_id_left_inv_app, F.mapComp_id_right_inv_app,
    Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
    Category.assoc]
  rw [← (F.mapId ⟨op S⟩).inv.toNatTrans.naturality_assoc K]
  rw [(F.map i.op.toLoc).toFunctor.map_comp b
    ((F.mapId ⟨op T⟩).inv.toNatTrans.app B')]
  simp only [Category.assoc]
  rw [← (F.map i.op.toLoc).toFunctor.map_comp_assoc
    ((F.mapId ⟨op T⟩).inv.toNatTrans.app B')
    ((F.mapId ⟨op T⟩).hom.toNatTrans.app B')]
  simp only [Cat.Hom.inv_hom_id_toNatTrans_app]
  simp only [← Category.assoc]
  rw [square]
  simp only [Cat.Hom.id_map, Category.assoc,
    Cat.Hom.inv_hom_id_toNatTrans_app_assoc, eqToIso.inv, PrelaxFunctor.map₂_eqToHom,
    Cat.eqToHom_app, eqToHom_trans]
  rw [(F.map i.op.toLoc).toFunctor.map_id]
  exact congrArg (fun z => a ≫ K ≫ z) (CategoryTheory.Category.id_comp _)

/-- The recovering isomorphism holds on every path, not just the finite generators. -/
def nativePathRecovery (law : D.Laws) (r : cover.I₀) :
    D.descendedPaths law ⋙ nativePolynomialPullback (cover.f r) ≅ D.localPaths r :=
  Paths.liftNatIso (D.nativeVertexRecovery r) (fun {a b} f => by
    simpa only [Functor.comp_map, descendedPaths, localPaths, Paths.lift_toPath] using
      D.nativeGeneratorRecovery law ⟨a, b, f⟩ r)

/-- Each original local named relation reflects globally using its original theory typing and actual C2 counits. -/
theorem descendedPaths_respectsRelations (law : D.Laws) :
    P.shape.RespectsRelations (D.descendedPaths law) := by
  intro relation
  apply nativePolynomialTotalHom_eq_of_fppf cover (D.descendedPaths_relation_base law relation)
  intro r
  let α := D.nativePathRecovery law r
  apply (cancel_mono (α.hom.app (P.shape.target relation))).1
  calc
    _ = α.hom.app (P.shape.source relation) ≫ (D.localPaths r).map (P.shape.left relation) :=
      α.hom.naturality _
    _ = α.hom.app (P.shape.source relation) ≫ (D.localPaths r).map (P.shape.right relation) := by
      rw [law.relation r relation]
    _ = _ := (α.hom.naturality _).symm

/-- The original finite data generates an actual functor on its original full path quotient. -/
def descendedDiagram (law : D.Laws) :
    P.shape.Execution ⥤ TotalCategory (sheafPolynomialDiagramSemantics X) :=
  P.shape.descend (D.descendedPaths law) (D.descendedPaths_respectsRelations law)

/-- The independently supplied local action descends to the same original full path quotient. -/
def localDiagram (law : D.Laws) (r : cover.I₀) :
    P.shape.Execution ⥤ TotalCategory (sheafPolynomialDiagramSemantics (cover.X r)) :=
  P.shape.descend (D.localPaths r) (law.relation r)

/-- Every original path is recovered literally by the generated Execution functor. -/
theorem descendedDiagram_map_path (law : D.Laws) {a b : P.shape.Vertex} (p : Quiver.Path a b) :
    (D.descendedDiagram law).map ((Quotient.functor P.shape.NamedRelation).map p) =
      (D.descendedPaths law).map p :=
  P.shape.descend_map_path (D.descendedPaths law) (D.descendedPaths_respectsRelations law) p

/-- Whole local recovery includes all quotient arrows and both inverse vertex maps. -/
def nativeDiagramRecovery (law : D.Laws) (r : cover.I₀) :
    D.descendedDiagram law ⋙ nativePolynomialPullback (cover.f r) ≅ D.localDiagram law r :=
  Quotient.natIsoLift P.shape.NamedRelation (D.nativePathRecovery law r)

/-- Execution recovery retains the original full vertex comparison in its forward direction. -/
theorem nativeDiagramRecovery_hom_app (law : D.Laws) (r : cover.I₀) (a : P.shape.Vertex) :
    (D.nativeDiagramRecovery law r).hom.app ((Quotient.functor P.shape.NamedRelation).obj a) =
      (D.nativeVertexRecovery r a).hom := rfl

/-- Execution recovery retains the original inverse of the whole vertex comparison. -/
theorem nativeDiagramRecovery_inv_app (law : D.Laws) (r : cover.I₀) (a : P.shape.Vertex) :
    (D.nativeDiagramRecovery law r).inv.app ((Quotient.functor P.shape.NamedRelation).obj a) =
      (D.nativeVertexRecovery r a).inv := rfl

end PolynomialCandidateLocalDiagram
end SHIGURE.ConstrainedChanges
