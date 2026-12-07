import ScratchD3.ExecutionRootV16
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramSupportedComparisons
import Formal.SHIGURE.Part3.SemanticChanges.TheoryRowsReindex

/-! # Actual CAN-1 records in the ordinary polynomial Execution category

The independent original semantic records and their whole native comparisons
are read through the genuine ordinary Execution diagram. Every generator H
remains an arbitrary primitive-preserving linear change. CAN-1's equivalence
acts on the record category, without asserting an equivalence of the ambient
ordinary category or dropping original parameters, fixed data and units.
-/

universe u v w c hc
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section AbstractPathComparison
variable {Q : Type v} [Quiver.{w} Q] {C : Type c} [Category.{hc} C]
  (F G : Paths Q ⥤ C) (components : ∀ q, F.obj q ≅ G.obj q)

/-- Naturality on the original generators extends to all ordinary paths.
The induction is entirely on abstract functors and component isomorphisms. -/
private theorem pathComparison_naturality
    (generators : ∀ {a b : Q} (e : a ⟶ b),
      F.map e.toPath ≫ (components b).hom = (components a).hom ≫ G.map e.toPath)
    {a b : Paths Q} (p : a ⟶ b) :
    F.map p ≫ (components b).hom = (components a).hom ≫ G.map p := by
  apply Paths.induction (P := fun {a b} p =>
    F.map p ≫ (components b).hom = (components a).hom ≫ G.map p) ?_ ?_ p
  · intro q
    change F.map (𝟙 ((Paths.of Q).obj q)) ≫ (components q).hom =
      (components q).hom ≫ G.map (𝟙 ((Paths.of Q).obj q))
    calc
      F.map (𝟙 ((Paths.of Q).obj q)) ≫ (components q).hom =
          (𝟙 _) ≫ (components q).hom :=
        congrArg (fun f => f ≫ (components q).hom) (F.map_id ((Paths.of Q).obj q))
      _ = (components q).hom := Category.id_comp _
      _ = (components q).hom ≫ (𝟙 _) := (Category.comp_id _).symm
      _ = (components q).hom ≫ G.map (𝟙 ((Paths.of Q).obj q)) :=
        congrArg (fun f => (components q).hom ≫ f) (G.map_id ((Paths.of Q).obj q)).symm
  · intro a b d p e ih
    have ih' : F.map p ≫ (components b).hom = (components a).hom ≫ G.map p := ih
    change F.map (p ≫ e.toPath) ≫ (components d).hom =
      (components a).hom ≫ G.map (p ≫ e.toPath)
    rw [Functor.map_comp, Functor.map_comp, Category.assoc,
      generators e, ← Category.assoc, ih', Category.assoc]

/-- Shared vertex isomorphisms and the original generator squares produce
one natural isomorphism on the entire ordinary path diagram. -/
def pathComparisonOfGenerators
    (generators : ∀ {a b : Q} (e : a ⟶ b),
      F.map e.toPath ≫ (components b).hom = (components a).hom ≫ G.map e.toPath) : F ≅ G :=
  NatIso.ofComponents components (pathComparison_naturality F G components generators)

end AbstractPathComparison

section AbstractNativeComparison
universe n hn z hz
variable {N : Type n} [Category.{hn} N] (F : TheorySemantics.{n,hn,z,hz} N)

/-- Read the existing complete comparison theorem before substituting any
actual polynomial model, endpoint or original whole comparison. -/
private theorem nativeComparisonSquare_readout
    {X₀ X₁ Y₀ Y₁ : TotalCategory F} {h : X₀ ⟶ X₁} {h' : Y₀ ⟶ Y₁}
    (comparison : TotalComparison F h h') :
    comparison.val.source.toHom ≫ h' = h ≫ comparison.val.target.toHom :=
  (comparison.val.square_iff h h').1 comparison.property

/-- Replace both complete comparison endpoints while the category,
arrows, comparison and replacement arrows are all independent variables.
The actual model application contains no endpoint equality recursor. -/
private theorem nativeComparisonSquare_withEndpoints
    {X₀ X₁ Y₀ Y₁ : TotalCategory F} {h : X₀ ⟶ X₁} {h' : Y₀ ⟶ Y₁}
    (comparison : TotalComparison F h h') (source : X₀ ⟶ Y₀) (target : X₁ ⟶ Y₁)
    (sourceReadout : comparison.val.source.toHom = source)
    (targetReadout : comparison.val.target.toHom = target) :
    source ≫ h' = h ≫ target := by
  have square := nativeComparisonSquare_readout F comparison
  rw [sourceReadout, targetReadout] at square
  exact square

/-- The existing fiber inclusion reads the same native endpoint with its
original mapId inverse. This equality is proved on abstract native fibers. -/
private theorem nativeIncludedEndpoint_hom (X : N)
    {A B : F.obj (.mk (Opposite.op X))} (a : A ≅ B) :
    (show TotalEndpointIso F (⟨X, A⟩ : TotalCategory F) ⟨X, B⟩ from
      ⟨Iso.refl X, a ≪≫ (Cat.Hom.toNatIso (F.mapId (.mk (Opposite.op X)))).symm.app B⟩).toHom =
        (Pseudofunctor.CoGrothendieck.ι F X).map a.hom := rfl

end AbstractNativeComparison

section OriginalRecordReader
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

/-- The original polynomial signature has no relational primitives. -/
private local instance polynomialExecutionRelEmpty (v : P.shape.Vertex) :
    IsEmpty (P.theory v).signature.Rel := P.relationEmpty v

/-- The original polynomial signature has no partial primitives. -/
private local instance polynomialExecutionPartialEmpty (v : P.shape.Vertex) :
    IsEmpty (P.theory v).signature.Partial := P.partialEmpty v

/-- Use the existing actual natural-model category at the original vertex,
with its two original empty-primitive dictionaries made explicit. -/
private local instance polynomialExecutionModelCategory (v : P.shape.Vertex) :
    Category.{u+1,u+1} (NaturalModels R (P.theory v)) :=
  @NaturalModels.instCategory R inferInstance (P.theory v)
    (polynomialExecutionRelEmpty P v) (polynomialExecutionPartialEmpty P v)

/-- Every original whole comparison has its actual native component in
the original model category at each vertex. -/
private def polynomialExecutionVertexModel (v : P.shape.Vertex) :
    SemanticDiagram P R ⥤ NaturalModels R (P.theory v) where
  obj D := ⟨P.rank v, D.models v⟩
  map a := (PolynomialTotalTerminals.naturalModelCategoryIso (a.vertexIso v)).hom
  map_id D := by
    apply NaturalModels.hom_ext
    intro K inst alg s x
    rfl
  map_comp a b := by
    apply NaturalModels.hom_ext
    intro K inst alg s x
    rfl

/-- Keep the owning main whole-model object as the literal object field,
while retaining the same original native vertex map and its actual eta.
The existing generic pointwise-HEq constructor transports only the functor
laws from the native composite; its data contains no composite object projection. -/
def polynomialExecutionVertexTotal (v : P.shape.Vertex) :
    SemanticDiagram P R ⥤ TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R) :=
  functorOfPointwiseHEq
    (polynomialExecutionVertexModel P v ⋙ Pseudofunctor.CoGrothendieck.ι
      (PolynomialTotalTerminals.polynomialTotalSemantics R)
      (PolynomialTotalTerminals.diagramPolynomialTheory P v))
    (fun D => PolynomialTotalTerminals.diagramTotalModel D v)
    (fun {_ _} a => (Pseudofunctor.CoGrothendieck.ι
      (PolynomialTotalTerminals.polynomialTotalSemantics R)
      (PolynomialTotalTerminals.diagramPolynomialTheory P v)).map
        (PolynomialTotalTerminals.naturalModelCategoryIso (a.vertexIso v)).hom)
    (fun _ => rfl) (fun {_ _} _ => HEq.rfl)

/-- The original comparison's source endpoint is the same original native
vertex map. The abstract inclusion readout prevents actual eta expansion. -/
private theorem polynomialExecution_comparison_source {D E : SemanticDiagram P R}
    (a : D ⟶ E) (e : P.shape.Edge) :
    (PolynomialTotalTerminals.diagramTotalComparison a e).val.source.toHom =
      (polynomialExecutionVertexTotal P e.1).map a :=
  nativeIncludedEndpoint_hom (PolynomialTotalTerminals.polynomialTotalSemantics R)
    (PolynomialTotalTerminals.diagramPolynomialTheory P e.1)
    (PolynomialTotalTerminals.naturalModelCategoryIso (a.vertexIso e.1))

/-- The target endpoint uses the same shared native vertex isomorphism
at every incident edge, read by the same abstract inclusion lemma. -/
private theorem polynomialExecution_comparison_target {D E : SemanticDiagram P R}
    (a : D ⟶ E) (e : P.shape.Edge) :
    (PolynomialTotalTerminals.diagramTotalComparison a e).val.target.toHom =
      (polynomialExecutionVertexTotal P e.2.1).map a :=
  nativeIncludedEndpoint_hom (PolynomialTotalTerminals.polynomialTotalSemantics R)
    (PolynomialTotalTerminals.diagramPolynomialTheory P e.2.1)
    (PolynomialTotalTerminals.naturalModelCategoryIso (a.vertexIso e.2.1))

/-- The two native generator constructors read the same original raw H.
The whole-arrow identification is proved on one original edge, before any
composition or comparison square contains either arrow head. -/
theorem polynomialExecution_original_generator (D : SemanticDiagram P R) (e : P.shape.Edge) :
    polynomialNativeTotalH (T := PolynomialTotalTerminals.diagramPolynomialTheory P e.1)
      (W := PolynomialTotalTerminals.diagramPolynomialTheory P e.2.1)
      (P.interpretation e) (D.edge e) = PolynomialTotalTerminals.diagramTotalChange D e := rfl

/-- CAN-1's existing whole square is consumed without asking the kernel to
identify native endpoints while specializing square_iff at actual model data. -/
theorem polynomialExecution_generator_square {D E : SemanticDiagram P R}
    (a : D ⟶ E) (e : P.shape.Edge) :
    (polynomialExecutionVertexTotal P e.1).map a ≫
        PolynomialTotalTerminals.diagramTotalChange E e =
      PolynomialTotalTerminals.diagramTotalChange D e ≫
        (polynomialExecutionVertexTotal P e.2.1).map a := by
  have square := nativeComparisonSquare_withEndpoints
    (PolynomialTotalTerminals.polynomialTotalSemantics R)
    (h := PolynomialTotalTerminals.diagramTotalChange D e)
    (h' := PolynomialTotalTerminals.diagramTotalChange E e)
    (PolynomialTotalTerminals.diagramTotalComparison a e)
    ((polynomialExecutionVertexTotal P e.1).map a)
    ((polynomialExecutionVertexTotal P e.2.1).map a)
    (polynomialExecution_comparison_source P a e)
    (polynomialExecution_comparison_target P a e)
  dsimp only [polynomialExecutionVertexTotal, functorOfPointwiseHEq] at square ⊢
  exact square

end OriginalRecordReader
end SHIGURE.ConstrainedChanges
end
