import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateDiagramComparison

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent Opposite
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialRealizations

namespace PolynomialCandidateDiagramComparison
variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
  {X : Scheme.{u}} {cover : FppfCover.{u,v} X}
  (D : PolynomialCandidateLocalDiagram P cover)
  (E : PolynomialCandidateLocalDiagram Q cover)
  (ρ : P.shape.Vertex ⥤q Q.shape.Vertex)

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

local notation "ep" => endpoint D E ρ a C compatible
local notation "vi" => vertexIso D E ρ a α ha C compatible

/-- The original C2 endpoint recovery has the exact scalar components of the same actual native counits. -/
private theorem vertexScalarRecovery (z : P.shape.Vertex) (r : cover.I₀) (s : (P.signature z).SortType) :
    (Scheme.Modules.pullback (cover.f r)).map ((ep z).onSort s).hom =
      (D.nativeFiberRecovery r z).hom.onSort s ≫ ((C z r).onSort s).hom ≫
        (E.nativeFiberRecovery r (ρ.obj z)).inv.onSort ((a z).onSort s) := by
  have h := congrArg Iso.hom
    (polynomialCandidateDescendedEndpoint_recovers (P.equation z) (Q.equation (ρ.obj z))
      (P.rank z) (Q.rank (ρ.obj z)) (P.degree z).toSheaf (Q.degree (ρ.obj z)).toSheaf
      cover (D.vertex z) (E.vertex (ρ.obj z)) (a z) (C z) (compatible z) r s)
  change (Scheme.Modules.pullback (cover.f r)).map ((ep z).onSort s).hom =
    (polynomialDescendedLocalModelIso (P.equation z) (P.rank z) (P.degree z).toSheaf
      cover (D.vertex z) r).hom.onSort s ≫ ((C z r).onSort s).hom ≫
    (polynomialDescendedLocalModelIso (Q.equation (ρ.obj z)) (Q.rank (ρ.obj z)) (Q.degree (ρ.obj z)).toSheaf
      cover (E.vertex (ρ.obj z)) r).inv.onSort ((a z).onSort s) at h
  have sourceReadout : (D.nativeFiberRecovery r z).hom.onSort s =
      (polynomialDescendedLocalModelIso (P.equation z) (P.rank z) (P.degree z).toSheaf
        cover (D.vertex z) r).hom.onSort s := by
    unfold PolynomialCandidateLocalDiagram.nativeFiberRecovery
    exact nativeBoundedPullbackCounit_hom_onSort
      (T := polynomialCandidateVertexTheory P z) (n := P.rank z) (d := (P.degree z).toSheaf)
      (cover.f r) (D.descendedModel z) ((D.vertex z).obj r)
      (polynomialDescendedLocalModelIso (P.equation z) (P.rank z) (P.degree z).toSheaf
        cover (D.vertex z) r) s
  have targetReadout : (E.nativeFiberRecovery r (ρ.obj z)).inv.onSort ((a z).onSort s) =
      (polynomialDescendedLocalModelIso (Q.equation (ρ.obj z)) (Q.rank (ρ.obj z)) (Q.degree (ρ.obj z)).toSheaf
        cover (E.vertex (ρ.obj z)) r).inv.onSort ((a z).onSort s) := by
    unfold PolynomialCandidateLocalDiagram.nativeFiberRecovery
    exact nativeBoundedPullbackCounit_inv_onSort
      (T := polynomialCandidateVertexTheory Q (ρ.obj z)) (n := Q.rank (ρ.obj z)) (d := (Q.degree (ρ.obj z)).toSheaf)
      (cover.f r) (E.descendedModel (ρ.obj z)) ((E.vertex (ρ.obj z)).obj r)
      (polynomialDescendedLocalModelIso (Q.equation (ρ.obj z)) (Q.rank (ρ.obj z)) (Q.degree (ρ.obj z)).toSheaf
        cover (E.vertex (ρ.obj z)) r) ((a z).onSort s)
  rw [sourceReadout, targetReadout]
  exact h

/-- The same original local endpoint is recovered as a whole native arrow between the actual two C2 counits. -/
theorem vertexRecoveryFormula (z : P.shape.Vertex) (r : cover.I₀) :
    nativeWholeRecoveryFormula
      ((nativePolynomialPullback (cover.f r)).map (vi z).hom)
      (localVertexIso D E ρ a α ha C r z).hom
      (D.nativeVertexRecovery r z) (E.nativeVertexRecovery r (ρ.obj z)) :=
  polynomialCandidateEndpointRecoveryFormula (cover.f r) (a z) (α z) (ha z)
    (D.descendedModel z) (E.descendedModel (ρ.obj z))
    ((D.vertex z).obj r) ((E.vertex (ρ.obj z)).obj r) (ep z) (C z r)
    (D.nativeFiberRecovery r z) (E.nativeFiberRecovery r (ρ.obj z))
    (D.nativeVertexRecovery r z) (E.nativeVertexRecovery r (ρ.obj z))
    rfl (by rfl) rfl (by rfl) (fun s => vertexScalarRecovery D E ρ a C compatible z r s)

/-- Original E generator recovery reads the restricted global action back to its independent original local action. -/
def restrictedPathRecovery (r : cover.I₀) :
    restrictedPaths E ρ lawE ⋙ nativePolynomialPullback (cover.f r) ≅ restrictedLocalPaths E ρ r :=
  nativePathsRecoveryOfFormula (Y := cover.X r)
    (ρ ⋙q E.descendedEdges lawE) (ρ ⋙q E.localEdges r) (nativePolynomialPullback (cover.f r))
    (fun z => E.nativeVertexRecovery r (ρ.obj z))
    (fun {z w} f => E.nativeGeneratorRecovery lawE (mappedEdge ρ ⟨z, w, f⟩) r)

/-- The same target counit recovers its entire restricted original Execution functor. -/
def restrictedDiagramRecovery (r : cover.I₀) :
    restrictedDiagram D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget ⋙ nativePolynomialPullback (cover.f r) ≅
      restrictedLocalDiagram D E ρ lawD a α ha C q edgeC sharedSource sharedTarget r :=
  Quotient.natIsoLift P.shape.NamedRelation (restrictedPathRecovery E ρ lawE r)

/-- The generated whole global comparison recovers the original whole local comparison on every Execution arrow. -/
theorem diagramIso_local_recovery (r : cover.I₀) :
    Functor.isoWhiskerRight (diagramIso D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget) (nativePolynomialPullback (cover.f r)) ≪≫
        restrictedDiagramRecovery D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget r =
      D.nativeDiagramRecovery lawD r ≪≫ localDiagramIso D E ρ lawD a α ha C q edgeC sharedSource sharedTarget r := by
  apply Iso.ext
  apply NatTrans.ext
  funext z
  rcases z with ⟨z⟩
  exact vertexRecoveryFormula D E ρ a α ha C compatible z r

/-- Whole local recovery also retains the original comparison's inverse natural transformation. -/
theorem diagramIso_local_inverse_recovery (r : cover.I₀) :
    (Functor.isoWhiskerRight (diagramIso D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget) (nativePolynomialPullback (cover.f r)) ≪≫
        restrictedDiagramRecovery D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget r).inv =
      (D.nativeDiagramRecovery lawD r ≪≫ localDiagramIso D E ρ lawD a α ha C q edgeC sharedSource sharedTarget r).inv :=
  congrArg Iso.inv (diagramIso_local_recovery D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget r)

/-- Restriction of an arbitrary whole global comparison uses the same original two counits, so its output is an actual original local comparison. -/
def restrictComparison
    (c : D.descendedDiagram lawD ≅ restrictedDiagram D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget) (r : cover.I₀) :
    D.localDiagram lawD r ≅ restrictedLocalDiagram D E ρ lawD a α ha C q edgeC sharedSource sharedTarget r :=
  (D.nativeDiagramRecovery lawD r).symm ≪≫
    Functor.isoWhiskerRight c (nativePolynomialPullback (cover.f r)) ≪≫
      restrictedDiagramRecovery D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget r

/-- Gluing the original compatible local comparison and restricting it recovers the same whole original local comparison. -/
theorem restrictComparison_diagramIso (r : cover.I₀) :
    restrictComparison D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget (diagramIso D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget) r =
      localDiagramIso D E ρ lawD a α ha C q edgeC sharedSource sharedTarget r := by
  unfold restrictComparison
  rw [diagramIso_local_recovery D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget r]
  exact Iso.symm_self_id_assoc _ _

/-- In the original global theory-label fiber, whole local recovery determines the whole global comparison uniquely, including on empty covers. -/
theorem diagramIso_unique
    (c : D.descendedDiagram lawD ≅ restrictedDiagram D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget)
    (theory : ∀ z : P.shape.Vertex,
      (c.hom.app ((Quotient.functor P.shape.NamedRelation).obj z)).base = ObjectProperty.homMk (α z).hom)
    (recovers : ∀ r, Functor.isoWhiskerRight c (nativePolynomialPullback (cover.f r)) ≪≫
      restrictedDiagramRecovery D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget r =
        D.nativeDiagramRecovery lawD r ≪≫ localDiagramIso D E ρ lawD a α ha C q edgeC sharedSource sharedTarget r) :
    c = diagramIso D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget := by
  apply nativePolynomialDiagramIso_eq_of_fppf cover
  · intro z
    rcases z with ⟨z⟩
    exact theory z
  · intro r
    apply Iso.ext
    apply (cancel_mono (restrictedDiagramRecovery D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget r).hom).1
    exact congrArg Iso.hom ((recovers r).trans
      (diagramIso_local_recovery D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget r).symm)

/-- Reading any original global comparison to the same independent local datum and gluing that datum returns the original whole comparison. -/
theorem diagramIso_of_restrictComparison
    (c : D.descendedDiagram lawD ≅ restrictedDiagram D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget)
    (theory : ∀ z : P.shape.Vertex,
      (c.hom.app ((Quotient.functor P.shape.NamedRelation).obj z)).base = ObjectProperty.homMk (α z).hom)
    (sameLocal : ∀ r, restrictComparison D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget c r = localDiagramIso D E ρ lawD a α ha C q edgeC sharedSource sharedTarget r) :
    diagramIso D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget = c := by
  symm
  apply diagramIso_unique D E ρ lawD lawE a α ha C compatible q edgeC sharedSource sharedTarget c theory
  intro r
  have h := congrArg (fun e => D.nativeDiagramRecovery lawD r ≪≫ e) (sameLocal r)
  simpa only [restrictComparison, Iso.self_symm_id_assoc] using h

end PolynomialCandidateDiagramComparison
end SHIGURE.ConstrainedChanges
