import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeDescent
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateComparisonDescent

/-! # All original global comparison fibers and whole Execution isomorphisms

This is the global comparison classifier used inside CAN2's descent packet.
It does not replace the separate compatible-local/global descent round trips.
The source is the independent original endpoint family and its original raw
edge equations, not an image condition or a supplied native natural iso.

## Implementation notes

Raw comparisons carry the bounded native endpoint maps and generator
squares. Whole comparisons form the fiber of Execution natural
isomorphisms with the prescribed theory component. Extending along Paths
and then taking the relation quotient gives one direction. The inverse
uses the existing endpoint classification on each vertex. Its uniqueness
identifies the selected raw data and gives the inverse laws. The two input
fppf covers may have independent cover-index universes.
-/

universe u v w
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidateGlobalHom
open AlgebraicGeometry CategoryTheory SchemeDescent Opposite
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialRealizations

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
  {X : Scheme.{u}} {coverD : FppfCover.{u,v} X} {coverE : FppfCover.{u,w} X}
  (D : PolynomialCandidateLocalDiagram P coverD) (E : PolynomialCandidateLocalDiagram Q coverE)
  (ρ : P.shape.Vertex ⥤q Q.shape.Vertex) (lawD : D.Laws) (lawE : E.Laws)
  (hTarget : P.shape.RespectsRelations (Paths.lift (ρ ⋙q E.descendedEdges lawE)))

/-- The original restricted second action descends by its already derived original relation witness. -/
def targetDiagram : P.shape.Execution ⥤ TotalCategory (sheafPolynomialDiagramSemantics X) :=
  P.shape.descend (Paths.lift (ρ ⋙q E.descendedEdges lawE)) hTarget

/-- Read the original second generator without changing either endpoint or its original translation. -/
def targetEdge (e : P.shape.Edge) : Q.shape.Edge := ⟨ρ.obj e.1, ρ.obj e.2.1, ρ.map e.2.2⟩

/-- The target generator starts at the image of the original source. -/
theorem targetEdge_source (e : P.shape.Edge) : (targetEdge ρ e).1 = ρ.obj e.1 := rfl

/-- The target generator ends at the image of the original target. -/
theorem targetEdge_target (e : P.shape.Edge) : (targetEdge ρ e).2.1 = ρ.obj e.2.1 := rfl

/-- The generator itself is the image of the original generator. -/
theorem targetEdge_generator (e : P.shape.Edge) : (targetEdge ρ e).2.2 = ρ.map e.2.2 := rfl

variable (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory (ρ.obj z)))
  (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory (ρ.obj z))
  (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
  (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
    (α e.1).hom ≫ Theory.ofInterpretation (Q.interpretation (targetEdge ρ e)))

/-- The original global comparison fiber: independent original endpoint data with precisely the original raw edge squares. -/
abbrev Raw :=
  {b : ∀ z : P.shape.Vertex, SheafPolynomialEndpointIso (a z)
      (D.descendedModel z) (E.descendedModel (ρ.obj z)) //
    ∀ e : P.shape.Edge, SheafPolynomialRawComparisonSquare (α e.1) (α e.2.1) (ha e.1) (ha e.2.1)
      (D.descendedChange lawD e) (E.descendedChange lawE (targetEdge ρ e)) (q e) (b e.1, b e.2.1)}

/-- All actual Execution comparisons in the original theory-isomorphism fiber, independently of a candidate presentation. -/
abbrev Whole :=
  {f : D.descendedDiagram lawD ≅ targetDiagram E ρ lawE hTarget //
    ∀ z : P.shape.Vertex, (TotalEndpointIso.ofIso
      (f.app ((Quotient.functor P.shape.NamedRelation).obj z))).theoryIso = ObjectProperty.isoMk _ (α z)}

/-- Evaluate a one-edge path of a lawful descended diagram to extract the generator square from
naturality in Theorem 8.6. -/
private theorem descendedPaths_map_generator {z w : P.shape.Vertex} (f : Quiver.Hom z w) :
    (D.descendedPaths lawD).map f.toPath = (D.descendedEdges lawD).map f :=
  Paths.lift_toPath (D.descendedEdges lawD) f

/-- Every actual whole natural iso supplies its original generator square, before any comparison data are extracted. -/
private theorem generatorNaturality
    (f : D.descendedDiagram lawD ≅ targetDiagram E ρ lawE hTarget) (e : P.shape.Edge) :
    ((D.descendedEdges lawD).map e.2.2) ≫
        (f.app ((Quotient.functor P.shape.NamedRelation).obj e.2.1)).hom =
      (f.app ((Quotient.functor P.shape.NamedRelation).obj e.1)).hom ≫
        (E.descendedEdges lawE).map (ρ.map e.2.2) := by
  simpa only [D.descendedDiagram_map_path, descendedPaths_map_generator, targetDiagram,
    FiniteDiagramPresentation.descend_map_path,
    Paths.lift_toPath, Prefunctor.comp_map] using
    f.hom.naturality ((Quotient.functor P.shape.NamedRelation).map e.2.2.toPath)

/-- A raw original comparison generates its whole native unary square by the completed G3 comparison API. -/
private theorem rawGeneratorFormula (b : Raw D E ρ lawD lawE a α ha q) (e : P.shape.Edge) :
    nativeWholeRecoveryFormula ((D.descendedEdges lawD).map e.2.2)
      ((E.descendedEdges lawE).map (ρ.map e.2.2))
      ((boundedModeEndpoint (a e.1) (α e.1) (ha e.1)
        (D.descendedModel e.1) (E.descendedModel (ρ.obj e.1)) (b.val e.1)).toIso)
      ((boundedModeEndpoint (a e.2.1) (α e.2.1) (ha e.2.1)
        (D.descendedModel e.2.1) (E.descendedModel (ρ.obj e.2.1)) (b.val e.2.1)).toIso) := by
  let c := SheafPolynomialChangeComparison.ofRawSquare (b.val e.1, b.val e.2.1) (b.property e)
  let mode := c.toModeComparison (α e.1) (α e.2.1) (ha e.1) (ha e.2.1)
    (D.descendedChange lawD e) (E.descendedChange lawE (targetEdge ρ e)) (q e)
  exact ((mode.val.square_iff _ _).1 mode.property).symm

/-- Original raw endpoints and all unary squares generate the whole Execution iso with the same theory labels. -/
def toWhole (b : Raw D E ρ lawD lawE a α ha q) : Whole D E ρ lawD lawE hTarget α := by
  let pathIso : D.descendedPaths lawD ≅ Paths.lift (ρ ⋙q E.descendedEdges lawE) :=
    Paths.liftNatIso
      (fun z => (boundedModeEndpoint (a z) (α z) (ha z)
        (D.descendedModel z) (E.descendedModel (ρ.obj z)) (b.val z)).toIso)
      (fun {z w} f => by
        simpa only [descendedPaths_map_generator, Paths.lift_toPath,
          Prefunctor.comp_map, nativeWholeRecoveryFormula] using
          rawGeneratorFormula D E ρ lawD lawE a α ha q b ⟨z, w, f⟩)
  refine ⟨Quotient.natIsoLift P.shape.NamedRelation pathIso, ?_⟩
  intro z
  change (TotalEndpointIso.ofIso
    ((boundedModeEndpoint (a z) (α z) (ha z)
      (D.descendedModel z) (E.descendedModel (ρ.obj z)) (b.val z)).toIso)).theoryIso = _
  rw [TotalEndpointIso.ofIso_toIso]
  rfl

/-- Every original whole native endpoint is recovered once through the completed G3 endpoint classification. -/
def readEndpoint (f : Whole D E ρ lawD lawE hTarget α) (z : P.shape.Vertex) :
    SheafPolynomialEndpointIso (a z) (D.descendedModel z) (E.descendedModel (ρ.obj z)) :=
  (boundedModeEndpoint_surjective (a z) (α z) (ha z) (D.descendedModel z) (E.descendedModel (ρ.obj z))
    (TotalEndpointIso.ofIso (f.val.app ((Quotient.functor P.shape.NamedRelation).obj z))) (f.property z)).choose

/-- Native recovery is the original whole endpoint, including its inverse, rather than just its scalar maps. -/
theorem readEndpoint_spec (f : Whole D E ρ lawD lawE hTarget α) (z : P.shape.Vertex) :
    boundedModeEndpoint (a z) (α z) (ha z) (D.descendedModel z) (E.descendedModel (ρ.obj z))
        (readEndpoint D E ρ lawD lawE hTarget a α ha f z) =
      TotalEndpointIso.ofIso (f.val.app ((Quotient.functor P.shape.NamedRelation).obj z)) :=
  (boundedModeEndpoint_surjective (a z) (α z) (ha z) (D.descendedModel z) (E.descendedModel (ρ.obj z))
    (TotalEndpointIso.ofIso (f.val.app ((Quotient.functor P.shape.NamedRelation).obj z))) (f.property z)).choose_spec

/-- Every whole Execution comparison recovers its original endpoint family and original raw edge equations. -/
def ofWhole (f : Whole D E ρ lawD lawE hTarget α) : Raw D E ρ lawD lawE a α ha q := by
  refine ⟨readEndpoint D E ρ lawD lawE hTarget a α ha f, ?_⟩
  intro e
  let H := D.descendedChange lawD e
  let K := E.descendedChange lawE (targetEdge ρ e)
  let native : TotalComparison (sheafPolynomialDiagramSemantics X)
      (boundedModeChange (P.interpretation e) (D.descendedModel e.1) (D.descendedModel e.2.1) H)
      (boundedModeChange (Q.interpretation (targetEdge ρ e))
        (E.descendedModel (ρ.obj e.1)) (E.descendedModel (ρ.obj e.2.1)) K) :=
    TotalComparison.ofArrowIso (Arrow.isoMk
      (f.val.app ((Quotient.functor P.shape.NamedRelation).obj e.1))
      (f.val.app ((Quotient.functor P.shape.NamedRelation).obj e.2.1))
      (generatorNaturality D E ρ lawD lawE hTarget f.val e).symm)
  have theories : native.val.source.theoryIso = ObjectProperty.isoMk _ (α e.1) ∧
      native.val.target.theoryIso = ObjectProperty.isoMk _ (α e.2.1) :=
    ⟨f.property e.1, f.property e.2.1⟩
  let equiv := boundedModeComparisonEquiv (α e.1) (α e.2.1) (ha e.1) (ha e.2.1) H K (q e)
  let raw := equiv.symm ⟨native, theories⟩
  have back : raw.toModeComparison (α e.1) (α e.2.1) (ha e.1) (ha e.2.1) H K (q e) = native :=
    congrArg Subtype.val (equiv.apply_symm_apply ⟨native, theories⟩)
  have dataBack := congrArg Subtype.val back
  have source := congrArg TotalComparisonData.source dataBack
  have target := congrArg TotalComparisonData.target dataBack
  have sourceSame : raw.val.1 = readEndpoint D E ρ lawD lawE hTarget a α ha f e.1 := by
    apply boundedModeEndpoint_injective (a e.1) (α e.1) (ha e.1)
      (D.descendedModel e.1) (E.descendedModel (ρ.obj e.1))
    exact source.trans (readEndpoint_spec D E ρ lawD lawE hTarget a α ha f e.1).symm
  have targetSame : raw.val.2 = readEndpoint D E ρ lawD lawE hTarget a α ha f e.2.1 := by
    apply boundedModeEndpoint_injective (a e.2.1) (α e.2.1) (ha e.2.1)
      (D.descendedModel e.2.1) (E.descendedModel (ρ.obj e.2.1))
    exact target.trans (readEndpoint_spec D E ρ lawD lawE hTarget a α ha f e.2.1).symm
  have pairSame : raw.val =
      (readEndpoint D E ρ lawD lawE hTarget a α ha f e.1,
       readEndpoint D E ρ lawD lawE hTarget a α ha f e.2.1) := Prod.ext sourceSame targetSame
  exact pairSame ▸ raw.rawSquare

/-- Reading an evaluated original raw comparison recovers every original endpoint, hence the entire comparison. -/
theorem ofWhole_toWhole (b : Raw D E ρ lawD lawE a α ha q) :
    ofWhole D E ρ lawD lawE hTarget a α ha q (toWhole D E ρ lawD lawE hTarget a α ha q b) = b := by
  apply Subtype.ext
  funext z
  apply boundedModeEndpoint_injective (a z) (α z) (ha z)
    (D.descendedModel z) (E.descendedModel (ρ.obj z))
  have recovered := readEndpoint_spec D E ρ lawD lawE hTarget a α ha
    (toWhole D E ρ lawD lawE hTarget a α ha q b) z
  change boundedModeEndpoint (a z) (α z) (ha z) (D.descendedModel z) (E.descendedModel (ρ.obj z))
      (readEndpoint D E ρ lawD lawE hTarget a α ha (toWhole D E ρ lawD lawE hTarget a α ha q b) z) =
    TotalEndpointIso.ofIso ((boundedModeEndpoint (a z) (α z) (ha z)
      (D.descendedModel z) (E.descendedModel (ρ.obj z)) (b.val z)).toIso) at recovered
  rw [TotalEndpointIso.ofIso_toIso] at recovered
  exact recovered

/-- Re-evaluation recovers every actual Execution comparison, on the whole natural iso and its original theory labels. -/
theorem toWhole_ofWhole (f : Whole D E ρ lawD lawE hTarget α) :
    toWhole D E ρ lawD lawE hTarget a α ha q (ofWhole D E ρ lawD lawE hTarget a α ha q f) = f := by
  apply Subtype.ext
  apply Iso.ext
  apply NatTrans.ext
  funext z
  rcases z with ⟨z⟩
  exact (congrArg (fun e => e.toHom)
    (readEndpoint_spec D E ρ lawD lawE hTarget a α ha f z)).trans
      (totalEndpointIso_ofIso_toHom (sheafPolynomialDiagramSemantics X)
        (f.val.app ((Quotient.functor P.shape.NamedRelation).obj z)))

/-- Both original global-comparison and actual whole-isomorphism round trips hold in every original α/a/q fiber. -/
def homEquiv : Raw D E ρ lawD lawE a α ha q ≃ Whole D E ρ lawD lawE hTarget α where
  toFun := toWhole D E ρ lawD lawE hTarget a α ha q
  invFun := ofWhole D E ρ lawD lawE hTarget a α ha q
  left_inv := ofWhole_toWhole D E ρ lawD lawE hTarget a α ha q
  right_inv := toWhole_ofWhole D E ρ lawD lawE hTarget a α ha q

end SHIGURE.ConstrainedChanges.PolynomialCandidateGlobalHom
