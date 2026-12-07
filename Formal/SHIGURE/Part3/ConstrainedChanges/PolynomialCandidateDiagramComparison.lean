import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeDescent
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateComparisonDescent

/-! # Original whole comparisons on a finite diagram's full Execution

The two independent original local diagrams may have different equation theories,
ranks and translations. The original generator map reads the second diagram on
the first shape. Original common-shape data use the identity generator map.
The comparison is assembled from original local endpoints and local edge squares;
no global comparison or completed square is an input.
-/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent Opposite
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialRealizations

/-- The original endpoint's whole forward map is exactly its original mixed H, with the representative equality retained in the input. -/
theorem polynomialCandidateEndpoint_toHom
    {X : Scheme.{u}} {S T : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds T.signature}
    (a : Interpretation S T) (α : S ≅ T) (ha : Theory.ofInterpretation a = α.hom)
    (A : SheafPolynomialModel X S m d) (B : SheafPolynomialModel X T n e)
    (c : SheafPolynomialEndpointIso a A B) :
    (boundedModeEndpoint a α ha A B c).toHom = boundedModeChange a A B c.toChange := by
  rcases α with ⟨hom, inv, hom_inv, inv_hom⟩
  change Theory.ofInterpretation a = hom at ha
  subst hom
  refine Pseudofunctor.CoGrothendieck.Hom.ext
    ((boundedModeEndpoint a (⟨Theory.ofInterpretation a, inv, hom_inv, inv_hom⟩ : S ≅ T)
      rfl A B c).toHom)
    (boundedModeChange a A B c.toChange) rfl ?_
  change (boundedModeEndpointStateEquiv a
      (⟨Theory.ofInterpretation a, inv, hom_inv, inv_hom⟩ : S ≅ T) rfl A B c).hom =
    LocallyFreePolynomialModels.boundedChangeHomEquiv a A B c.toChange
  simp only [boundedModeEndpointStateEquiv, Equiv.trans_apply, Equiv.coe_fn_mk,
    eqToIso_refl]
  rfl

/-- Original C2 scalar endpoint recovery supplies the whole native square on the same actual counits; theory representative elimination occurs while all models are variables. -/
theorem polynomialCandidateEndpointRecoveryFormula
    {X Y : Scheme.{u}} (f : Y ⟶ X) {S T : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds T.signature}
    (a : Interpretation S T) (α : S ≅ T) (ha : Theory.ofInterpretation a = α.hom)
    (A : SheafPolynomialModel X S m d) (B : SheafPolynomialModel X T n e)
    (A' : SheafPolynomialModel Y S m d) (B' : SheafPolynomialModel Y T n e)
    (c : SheafPolynomialEndpointIso a A B) (c' : SheafPolynomialEndpointIso a A' B')
    (u : ((nativePolynomialPullback f).obj (boundedModeObject A)).fiber ≅ (boundedModeObject A').fiber)
    (v : ((nativePolynomialPullback f).obj (boundedModeObject B)).fiber ≅ (boundedModeObject B').fiber)
    (εA : (nativePolynomialPullback f).obj (boundedModeObject A) ≅ boundedModeObject A')
    (εB : (nativePolynomialPullback f).obj (boundedModeObject B) ≅ boundedModeObject B')
    (baseA : εA.hom.base = 𝟙 (boundedModeObject A).base)
    (stateA : HEq εA.hom.fiber
      (u.hom ≫ ((sheafPolynomialDiagramSemantics Y).mapId ⟨op (boundedModeObject A).base⟩).inv.toNatTrans.app
        (boundedModeObject A').fiber))
    (baseB : εB.hom.base = 𝟙 (boundedModeObject B).base)
    (stateB : HEq εB.hom.fiber
      (v.hom ≫ ((sheafPolynomialDiagramSemantics Y).mapId ⟨op (boundedModeObject B).base⟩).inv.toNatTrans.app
        (boundedModeObject B').fiber))
    (recovery : ∀ s, (Scheme.Modules.pullback f).map (c.onSort s).hom =
      u.hom.onSort s ≫ (c'.onSort s).hom ≫ v.inv.onSort (a.onSort s)) :
    nativeWholeRecoveryFormula
      ((nativePolynomialPullback f).map (boundedModeEndpoint a α ha A B c).toHom)
      (boundedModeEndpoint a α ha A' B' c').toHom εA εB := by
  rcases α with ⟨hom, inv, hom_inv, inv_hom⟩
  change Theory.ofInterpretation a = hom at ha
  subst hom
  rw [polynomialCandidateEndpoint_toHom a
      (⟨Theory.ofInterpretation a, inv, hom_inv, inv_hom⟩ : S ≅ T) rfl A B c,
    polynomialCandidateEndpoint_toHom a
      (⟨Theory.ofInterpretation a, inv, hom_inv, inv_hom⟩ : S ≅ T) rfl A' B' c']
  have recover := nativeWholeObjectsRecoverySquare (Y := Y)
    (U := (nativePolynomialPullback f).obj (boundedModeObject A))
    (V := (nativePolynomialPullback f).obj (boundedModeObject B))
    ((nativePolynomialPullback f).map (boundedModeChange a A B c.toChange))
    (boundedModeObject A') (boundedModeObject B') rfl rfl
  dsimp only [boundedModeObject] at recover
  refine recover (boundedModeChange a A' B' c'.toChange) εA εB rfl u v baseA stateA baseB stateB ?_
  intro s
  apply heq_of_eq
  have pulled :
      (((nativePolynomialPullback f).map (boundedModeChange a A B c.toChange)).fiber).onSort s =
        (Scheme.Modules.pullback f).map (c.onSort s).hom :=
    (polynomialModeCoefficientChange_onSort (i := a) (A := A) (B := B) (H := c.toChange) f s).trans rfl
  have state : (boundedModeChange a A' B' c'.toChange).fiber.onSort s = (c'.onSort s).hom := rfl
  have target :
      (((sheafPolynomialDiagramSemantics Y).map
        (boundedModeChange a A' B' c'.toChange).base.op.toLoc).toFunctor.map v.inv).onSort s =
          v.inv.onSort (a.onSort s) :=
    LocallyFreePolynomialModels.interpretationPullbackFunctor_map_onSort
      (X := Y) (S := S) (T := T) a v.inv s
  exact pulled.trans ((recovery s).trans
    (congrArg₂ (fun x y => u.hom.onSort s ≫ x ≫ y) state.symm target.symm))


/-- Congruence of the existing C2 endpoint choice retains the same raw local family and proof-irrelevant compatibility. -/
private theorem polynomialCandidateDescendedEndpoint_congr
    {sigS sigT : Signature.{u}}
    [IsEmpty sigS.Rel] [IsEmpty sigS.Partial] [IsEmpty sigT.Rel] [IsEmpty sigT.Partial]
    {IS IT : Type u} (ES : IS → ActualPolynomialEquation sigS)
    (ET : IT → ActualPolynomialEquation sigT)
    (m : sigS.SortType → ℕ) (n : sigT.SortType → ℕ)
    (dA : SheafPolynomialDegreeBounds sigS) (dB : SheafPolynomialDegreeBounds sigT)
    {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (DS : FppfPolynomialDescentData (equationTheory ES) m dA cover)
    (DT : FppfPolynomialDescentData (equationTheory ET) n dB cover)
    (a : Interpretation (equationTheory ES) (equationTheory ET))
    (C C' : ∀ r, SheafPolynomialEndpointIso a (DS.obj r) (DT.obj r))
    (compatible : PolynomialMixedCompatible ES ET m n dA dB cover DS DT a (fun r => (C r).toChange))
    (compatible' : PolynomialMixedCompatible ES ET m n dA dB cover DS DT a (fun r => (C' r).toChange))
    (same : C = C') :
    polynomialCandidateDescendedEndpoint ES ET m n dA dB cover DS DT a C compatible =
      polynomialCandidateDescendedEndpoint ES ET m n dA dB cover DS DT a C' compatible' := by
  cases same
  rfl

namespace PolynomialCandidateDiagramComparison
variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
  {X : Scheme.{u}} {cover : FppfCover.{u,v} X}
  (D : PolynomialCandidateLocalDiagram P cover)
  (E : PolynomialCandidateLocalDiagram Q cover)
  (ρ : P.shape.Vertex ⥤q Q.shape.Vertex)

/-- The original generator map retains both endpoint names of each second-diagram generator. -/
def mappedEdge (e : P.shape.Edge) : Q.shape.Edge :=
  ⟨ρ.obj e.1, ρ.obj e.2.1, ρ.map e.2.2⟩

variable (lawD : D.Laws) (lawE : E.Laws)
  (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory (ρ.obj z)))
  (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory (ρ.obj z))
  (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
  (C : ∀ z r, SheafPolynomialEndpointIso (a z) ((D.vertex z).obj r) ((E.vertex (ρ.obj z)).obj r))
  (compatible : ∀ z, PolynomialMixedCompatible (P.equation z) (Q.equation (ρ.obj z))
    (P.rank z) (Q.rank (ρ.obj z)) (P.degree z).toSheaf (Q.degree (ρ.obj z)).toSheaf
    cover (D.vertex z) (E.vertex (ρ.obj z)) (a z) (fun r => (C z r).toChange))
  (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
    (α e.1).hom ≫ Theory.ofInterpretation (Q.interpretation (mappedEdge ρ e)))
  (edgeC : ∀ (e : P.shape.Edge) r,
    SheafPolynomialChangeComparison (α e.1) (α e.2.1) (ha e.1) (ha e.2.1)
      (D.edge e r) (E.edge (mappedEdge ρ e) r) (q e))
  (sharedSource : ∀ e r, (edgeC e r).val.1 = C e.1 r)
  (sharedTarget : ∀ e r, (edgeC e r).val.2 = C e.2.1 r)

/-- Generate each original shared vertex endpoint once, independently of every incident generator. -/
def endpoint (z : P.shape.Vertex) :
    SheafPolynomialEndpointIso (a z) (D.descendedModel z) (E.descendedModel (ρ.obj z)) :=
  polynomialCandidateDescendedEndpoint (P.equation z) (Q.equation (ρ.obj z))
    (P.rank z) (Q.rank (ρ.obj z)) (P.degree z).toSheaf (Q.degree (ρ.obj z)).toSheaf
    cover (D.vertex z) (E.vertex (ρ.obj z)) (a z) (C z) (compatible z)

/-- Its native whole isomorphism retains the original theory iso and both original state maps. -/
def vertexIso (z : P.shape.Vertex) : D.globalVertex z ≅ E.globalVertex (ρ.obj z) :=
  (boundedModeEndpoint (a z) (α z) (ha z) (D.descendedModel z) (E.descendedModel (ρ.obj z))
    (endpoint D E ρ a C compatible z)).toIso

include compatible sharedSource in
/-- Original shared-source compatibility is exactly the existing C2 source condition, with no edge-dependent endpoint. -/
private theorem sourceCompatible (e : P.shape.Edge) :
    PolynomialMixedCompatible (P.equation e.1) (Q.equation (ρ.obj e.1))
      (P.rank e.1) (Q.rank (ρ.obj e.1)) (P.degree e.1).toSheaf (Q.degree (ρ.obj e.1)).toSheaf
      cover (D.vertex e.1) (E.vertex (ρ.obj e.1)) (a e.1) (fun r => (edgeC e r).val.1.toChange) := by
  have same : (fun r => (edgeC e r).val.1.toChange) = (fun r => (C e.1 r).toChange) := by
    funext r
    exact congrArg (fun c : SheafPolynomialEndpointIso (a e.1)
      ((D.vertex e.1).obj r) ((E.vertex (ρ.obj e.1)).obj r) => c.toChange) (sharedSource e r)
  rw [same]
  exact compatible e.1

include compatible sharedTarget in
/-- The same original target endpoint compatibility is shared by every incident edge. -/
private theorem targetCompatible (e : P.shape.Edge) :
    PolynomialMixedCompatible (P.equation e.2.1) (Q.equation (ρ.obj e.2.1))
      (P.rank e.2.1) (Q.rank (ρ.obj e.2.1)) (P.degree e.2.1).toSheaf (Q.degree (ρ.obj e.2.1)).toSheaf
      cover (D.vertex e.2.1) (E.vertex (ρ.obj e.2.1)) (a e.2.1) (fun r => (edgeC e r).val.2.toChange) := by
  have same : (fun r => (edgeC e r).val.2.toChange) = (fun r => (C e.2.1 r).toChange) := by
    funext r
    exact congrArg (fun c : SheafPolynomialEndpointIso (a e.2.1)
      ((D.vertex e.2.1).obj r) ((E.vertex (ρ.obj e.2.1)).obj r) => c.toChange) (sharedTarget e r)
  rw [same]
  exact compatible e.2.1

/-- Existing C2 descent generates the full original four-theory comparison at each generator. -/
def edgeComparison (e : P.shape.Edge) :
    SheafPolynomialChangeComparison (α e.1) (α e.2.1) (ha e.1) (ha e.2.1)
      (D.descendedChange lawD e) (E.descendedChange lawE (mappedEdge ρ e)) (q e) :=
  polynomialMixedDescendedComparison
    (P.equation e.1) (P.equation e.2.1) (Q.equation (ρ.obj e.1)) (Q.equation (ρ.obj e.2.1))
    (P.rank e.1) (P.rank e.2.1) (Q.rank (ρ.obj e.1)) (Q.rank (ρ.obj e.2.1))
    (P.degree e.1).toSheaf (P.degree e.2.1).toSheaf
    (Q.degree (ρ.obj e.1)).toSheaf (Q.degree (ρ.obj e.2.1)).toSheaf
    cover (D.vertex e.1) (D.vertex e.2.1) (E.vertex (ρ.obj e.1)) (E.vertex (ρ.obj e.2.1))
    (P.interpretation e) (Q.interpretation (mappedEdge ρ e)) (α e.1) (α e.2.1) (ha e.1) (ha e.2.1) (q e)
    (D.edge e) (E.edge (mappedEdge ρ e)) (lawD.edge e) (lawE.edge (mappedEdge ρ e)) (edgeC e)
    (sourceCompatible D E ρ a α ha C compatible q edgeC sharedSource e)
    (targetCompatible D E ρ a α ha C compatible q edgeC sharedTarget e)

local notation "gC" => edgeComparison D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget
local notation "ep" => endpoint D E ρ a C compatible
local notation "vi" => vertexIso D E ρ a α ha C compatible

/-- The original source comparison on each incident edge equals the endpoint generated once at that vertex. -/
theorem sourceShared (e : P.shape.Edge) : (gC e).val.1 = ep e.1 := by
  calc
    (gC e).val.1 = polynomialCandidateDescendedEndpoint
        (P.equation e.1) (Q.equation (ρ.obj e.1)) (P.rank e.1) (Q.rank (ρ.obj e.1))
        (P.degree e.1).toSheaf (Q.degree (ρ.obj e.1)).toSheaf
        cover (D.vertex e.1) (E.vertex (ρ.obj e.1)) (a e.1)
        (fun r => (edgeC e r).val.1)
        (sourceCompatible D E ρ a α ha C compatible q edgeC sharedSource e) :=
      polynomialCandidateDescendedComparison_source_shared
      (P.equation e.1) (P.equation e.2.1) (Q.equation (ρ.obj e.1)) (Q.equation (ρ.obj e.2.1))
      (P.rank e.1) (P.rank e.2.1) (Q.rank (ρ.obj e.1)) (Q.rank (ρ.obj e.2.1))
      (P.degree e.1).toSheaf (P.degree e.2.1).toSheaf
      (Q.degree (ρ.obj e.1)).toSheaf (Q.degree (ρ.obj e.2.1)).toSheaf
      cover (D.vertex e.1) (D.vertex e.2.1) (E.vertex (ρ.obj e.1)) (E.vertex (ρ.obj e.2.1))
      (P.interpretation e) (Q.interpretation (mappedEdge ρ e)) (α e.1) (α e.2.1) (ha e.1) (ha e.2.1) (q e)
      (D.edge e) (E.edge (mappedEdge ρ e)) (lawD.edge e) (lawE.edge (mappedEdge ρ e)) (edgeC e)
      (sourceCompatible D E ρ a α ha C compatible q edgeC sharedSource e)
      (targetCompatible D E ρ a α ha C compatible q edgeC sharedTarget e)
    _ = ep e.1 := polynomialCandidateDescendedEndpoint_congr
      (P.equation e.1) (Q.equation (ρ.obj e.1)) (P.rank e.1) (Q.rank (ρ.obj e.1))
      (P.degree e.1).toSheaf (Q.degree (ρ.obj e.1)).toSheaf
      cover (D.vertex e.1) (E.vertex (ρ.obj e.1)) (a e.1)
      (fun r => (edgeC e r).val.1) (C e.1)
      (sourceCompatible D E ρ a α ha C compatible q edgeC sharedSource e) (compatible e.1)
      (funext (sharedSource e))

/-- The original target comparison on each incident edge equals the endpoint generated once at that vertex. -/
theorem targetShared (e : P.shape.Edge) : (gC e).val.2 = ep e.2.1 := by
  calc
    (gC e).val.2 = polynomialCandidateDescendedEndpoint
        (P.equation e.2.1) (Q.equation (ρ.obj e.2.1)) (P.rank e.2.1) (Q.rank (ρ.obj e.2.1))
        (P.degree e.2.1).toSheaf (Q.degree (ρ.obj e.2.1)).toSheaf
        cover (D.vertex e.2.1) (E.vertex (ρ.obj e.2.1)) (a e.2.1)
        (fun r => (edgeC e r).val.2)
        (targetCompatible D E ρ a α ha C compatible q edgeC sharedTarget e) :=
      polynomialCandidateDescendedComparison_target_shared
      (P.equation e.1) (P.equation e.2.1) (Q.equation (ρ.obj e.1)) (Q.equation (ρ.obj e.2.1))
      (P.rank e.1) (P.rank e.2.1) (Q.rank (ρ.obj e.1)) (Q.rank (ρ.obj e.2.1))
      (P.degree e.1).toSheaf (P.degree e.2.1).toSheaf
      (Q.degree (ρ.obj e.1)).toSheaf (Q.degree (ρ.obj e.2.1)).toSheaf
      cover (D.vertex e.1) (D.vertex e.2.1) (E.vertex (ρ.obj e.1)) (E.vertex (ρ.obj e.2.1))
      (P.interpretation e) (Q.interpretation (mappedEdge ρ e)) (α e.1) (α e.2.1) (ha e.1) (ha e.2.1) (q e)
      (D.edge e) (E.edge (mappedEdge ρ e)) (lawD.edge e) (lawE.edge (mappedEdge ρ e)) (edgeC e)
      (sourceCompatible D E ρ a α ha C compatible q edgeC sharedSource e)
      (targetCompatible D E ρ a α ha C compatible q edgeC sharedTarget e)
    _ = ep e.2.1 := polynomialCandidateDescendedEndpoint_congr
      (P.equation e.2.1) (Q.equation (ρ.obj e.2.1)) (P.rank e.2.1) (Q.rank (ρ.obj e.2.1))
      (P.degree e.2.1).toSheaf (Q.degree (ρ.obj e.2.1)).toSheaf
      cover (D.vertex e.2.1) (E.vertex (ρ.obj e.2.1)) (a e.2.1)
      (fun r => (edgeC e r).val.2) (C e.2.1)
      (targetCompatible D E ρ a α ha C compatible q edgeC sharedTarget e) (compatible e.2.1)
      (funext (sharedTarget e))

include q edgeC sharedSource sharedTarget in
/-- Original local comparisons generate the actual whole generator square on the same two shared whole endpoints. -/
theorem generatorFormula (e : P.shape.Edge) :
    nativeWholeRecoveryFormula ((D.descendedEdges lawD).map e.2.2)
      ((E.descendedEdges lawE).map (ρ.map e.2.2)) (vi e.1) (vi e.2.1) := by
  have endpoints : (gC e).val = (ep e.1, ep e.2.1) := Prod.ext
    (sourceShared D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget e)
    (targetShared D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget e)
  let c : SheafPolynomialChangeComparison (α e.1) (α e.2.1) (ha e.1) (ha e.2.1)
      (D.descendedChange lawD e) (E.descendedChange lawE (mappedEdge ρ e)) (q e) :=
    SheafPolynomialChangeComparison.ofRawSquare (ep e.1, ep e.2.1) (endpoints ▸ (gC e).rawSquare)
  let mode := c.toModeComparison (α e.1) (α e.2.1) (ha e.1) (ha e.2.1)
    (D.descendedChange lawD e) (E.descendedChange lawE (mappedEdge ρ e)) (q e)
  exact ((mode.val.square_iff _ _).1 mode.property).symm

/-- The second original generated action is read on the first original generator shape, without changing any model or H. -/
def restrictedPaths := Paths.lift (ρ ⋙q E.descendedEdges lawE)

/-- The original local endpoint and edge families generate a whole comparison on all paths of arbitrary length. -/
def pathIso : D.descendedPaths lawD ≅ restrictedPaths E ρ lawE :=
  Paths.liftNatIso (F := D.descendedPaths lawD) (G := restrictedPaths E ρ lawE)
    vi (fun {z w} f => by
      simpa only [PolynomialCandidateLocalDiagram.descendedPaths, restrictedPaths,
        Paths.lift_toPath, Prefunctor.comp_map, nativeWholeRecoveryFormula] using
        (generatorFormula D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget ⟨z, w, f⟩))

include lawD a α ha C compatible q edgeC sharedSource sharedTarget in
/-- The target restriction respects every original named relation by its generated whole comparison with the original source. -/
theorem restrictedPaths_respectsRelations : P.shape.RespectsRelations (restrictedPaths E ρ lawE) := by
  intro relation
  let c := pathIso D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget
  apply (cancel_epi (c.hom.app (P.shape.source relation))).1
  calc
    _ = (D.descendedPaths lawD).map (P.shape.left relation) ≫ c.hom.app (P.shape.target relation) :=
      (c.hom.naturality _).symm
    _ = (D.descendedPaths lawD).map (P.shape.right relation) ≫ c.hom.app (P.shape.target relation) := by
      rw [D.descendedPaths_respectsRelations lawD relation]
    _ = _ := c.hom.naturality _

/-- The original target action restricted along the original generators descends to the source's full Execution quotient. -/
def restrictedDiagram : P.shape.Execution ⥤ TotalCategory (sheafPolynomialDiagramSemantics X) :=
  P.shape.descend (restrictedPaths E ρ lawE)
    (restrictedPaths_respectsRelations D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget)

/-- Both original local diagram inputs generate their whole comparison on every original Execution arrow. -/
def diagramIso : D.descendedDiagram lawD ≅ restrictedDiagram D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget :=
  Quotient.natIsoLift P.shape.NamedRelation (pathIso D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget)

/-- All incident comparisons retain the same once-generated whole vertex map. -/
theorem diagramIso_hom_app (z : P.shape.Vertex) :
    (diagramIso D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget).hom.app ((Quotient.functor P.shape.NamedRelation).obj z) =
      (vi z).hom := rfl

/-- The same full Execution comparison retains every original inverse whole vertex map. -/
theorem diagramIso_inv_app (z : P.shape.Vertex) :
    (diagramIso D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget).inv.app ((Quotient.functor P.shape.NamedRelation).obj z) =
      (vi z).inv := rfl

/-- Each original local endpoint is read in the actual native row, before any global endpoint is chosen. -/
def localVertexIso (r : cover.I₀) (z : P.shape.Vertex) :
    D.localVertex r z ≅ E.localVertex r (ρ.obj z) :=
  (boundedModeEndpoint (a z) (α z) (ha z) ((D.vertex z).obj r) ((E.vertex (ρ.obj z)).obj r)
    (C z r)).toIso

include q edgeC sharedSource sharedTarget in
/-- Every original local edge comparison gives its exact whole native square on the shared local endpoint pair. -/
theorem localGeneratorFormula (e : P.shape.Edge) (r : cover.I₀) :
    nativeWholeRecoveryFormula ((D.localEdges r).map e.2.2)
      ((E.localEdges r).map (ρ.map e.2.2))
      (localVertexIso D E ρ a α ha C r e.1) (localVertexIso D E ρ a α ha C r e.2.1) := by
  have endpoints : (edgeC e r).val = (C e.1 r, C e.2.1 r) :=
    Prod.ext (sharedSource e r) (sharedTarget e r)
  let c : SheafPolynomialChangeComparison (α e.1) (α e.2.1) (ha e.1) (ha e.2.1)
      (D.edge e r) (E.edge (mappedEdge ρ e) r) (q e) :=
    SheafPolynomialChangeComparison.ofRawSquare (C e.1 r, C e.2.1 r)
      (endpoints ▸ (edgeC e r).rawSquare)
  let mode := c.toModeComparison (α e.1) (α e.2.1) (ha e.1) (ha e.2.1)
    (D.edge e r) (E.edge (mappedEdge ρ e) r) (q e)
  exact ((mode.val.square_iff _ _).1 mode.property).symm

/-- The independently supplied original target local action is read on the first original shape. -/
def restrictedLocalPaths (r : cover.I₀) := Paths.lift (ρ ⋙q E.localEdges r)

/-- The original local whole comparison acts on every path, with one local endpoint shared by all incident edges. -/
def localPathIso (r : cover.I₀) :
    D.localPaths r ≅ restrictedLocalPaths E ρ r :=
  Paths.liftNatIso (F := D.localPaths r) (G := restrictedLocalPaths E ρ r)
    (localVertexIso D E ρ a α ha C r) (fun {z w} f => by
      simpa only [PolynomialCandidateLocalDiagram.localPaths, restrictedLocalPaths,
        Paths.lift_toPath, Prefunctor.comp_map, nativeWholeRecoveryFormula] using
        (localGeneratorFormula D E ρ a α ha C q edgeC sharedSource sharedTarget ⟨z, w, f⟩ r))

include lawD a α ha C q edgeC sharedSource sharedTarget in
/-- Original local named relations hold for the restricted target action by its original all-path comparison. -/
theorem restrictedLocalPaths_respectsRelations (r : cover.I₀) :
    P.shape.RespectsRelations (restrictedLocalPaths E ρ r) := by
  intro relation
  let c := localPathIso D E ρ a α ha C q edgeC sharedSource sharedTarget r
  apply (cancel_epi (c.hom.app (P.shape.source relation))).1
  calc
    _ = (D.localPaths r).map (P.shape.left relation) ≫ c.hom.app (P.shape.target relation) :=
      (c.hom.naturality _).symm
    _ = (D.localPaths r).map (P.shape.right relation) ≫ c.hom.app (P.shape.target relation) := by
      rw [lawD.relation r relation]
    _ = _ := c.hom.naturality _

/-- The independently given original target local action descends on the whole source Execution category. -/
def restrictedLocalDiagram (r : cover.I₀) :
    P.shape.Execution ⥤ TotalCategory (sheafPolynomialDiagramSemantics (cover.X r)) :=
  P.shape.descend (restrictedLocalPaths E ρ r)
    (restrictedLocalPaths_respectsRelations D E ρ lawD a α ha C q edgeC sharedSource sharedTarget r)

/-- The original local comparison, before global descent, is an actual natural iso on every Execution arrow. -/
def localDiagramIso (r : cover.I₀) :
    D.localDiagram lawD r ≅ restrictedLocalDiagram D E ρ lawD a α ha C q edgeC sharedSource sharedTarget r :=
  Quotient.natIsoLift P.shape.NamedRelation
    (localPathIso D E ρ a α ha C q edgeC sharedSource sharedTarget r)

/-- Local whole comparison recovers every independently supplied original forward endpoint. -/
theorem localDiagramIso_hom_app (r : cover.I₀) (z : P.shape.Vertex) :
    (localDiagramIso D E ρ lawD a α ha C q edgeC sharedSource sharedTarget r).hom.app
      ((Quotient.functor P.shape.NamedRelation).obj z) =
        (localVertexIso D E ρ a α ha C r z).hom := rfl

/-- The same original local comparison retains every independent original inverse endpoint. -/
theorem localDiagramIso_inv_app (r : cover.I₀) (z : P.shape.Vertex) :
    (localDiagramIso D E ρ lawD a α ha C q edgeC sharedSource sharedTarget r).inv.app
      ((Quotient.functor P.shape.NamedRelation).obj z) =
        (localVertexIso D E ρ a α ha C r z).inv := rfl

end PolynomialCandidateDiagramComparison
end SHIGURE.ConstrainedChanges
