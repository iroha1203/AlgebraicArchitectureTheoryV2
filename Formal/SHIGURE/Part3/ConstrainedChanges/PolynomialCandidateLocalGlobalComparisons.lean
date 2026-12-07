import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateEndpointComparisonDescent
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateGlobalComparisons

/-! # The same original compatible local Hom and whole global Execution Hom

The component endpoint descent equivalence is restricted by the original raw
edge equations. Local reading uses actual pullback and the original inverse
model counits. Both directions retain the same original α, representatives,
theory square q and full primitive maps. The source is not an image condition.
-/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidateLocalGlobalHom
open AlgebraicGeometry CategoryTheory SchemeDescent Opposite
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialRealizations

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
  {X : Scheme.{u}} {cover : FppfCover.{u,v} X}
  (D : PolynomialCandidateLocalDiagram P cover) (E : PolynomialCandidateLocalDiagram Q cover)
  (ρ : P.shape.Vertex ⥤q Q.shape.Vertex) (lawD : D.Laws) (lawE : E.Laws)
  (hTarget : P.shape.RespectsRelations (Paths.lift (ρ ⋙q E.descendedEdges lawE)))
  (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory (ρ.obj z)))
  (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory (ρ.obj z))
  (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
  (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
    (α e.1).hom ≫ Theory.ofInterpretation (Q.interpretation (PolynomialCandidateGlobalHom.targetEdge ρ e)))

/-- The exact original local comparison Hom: one compatible endpoint family per vertex, shared by every original local generator square. -/
abbrev Local :=
  {C : ∀ z : P.shape.Vertex,
      PolynomialCandidateLocalEndpoint (P.equation z) (Q.equation (ρ.obj z))
        (P.rank z) (Q.rank (ρ.obj z)) (P.degree z).toSheaf (Q.degree (ρ.obj z)).toSheaf
        cover (D.vertex z) (E.vertex (ρ.obj z)) (a z) //
    ∀ (e : P.shape.Edge) r, SheafPolynomialRawComparisonSquare
      (α e.1) (α e.2.1) (ha e.1) (ha e.2.1) (D.edge e r)
      (E.edge (PolynomialCandidateGlobalHom.targetEdge ρ e) r) (q e) ((C e.1).val r, (C e.2.1).val r)}

/-- Use the original endpoint descent equivalence at each shared vertex once. -/
def vertexEquiv (z : P.shape.Vertex) :=
  polynomialCandidateEndpointDescentEquiv (P.equation z) (Q.equation (ρ.obj z))
    (P.rank z) (Q.rank (ρ.obj z)) (P.degree z).toSheaf (Q.degree (ρ.obj z)).toSheaf
    cover (D.vertex z) (E.vertex (ρ.obj z)) (a z)

/-- Existing C2 full-comparison descent reflects the original local generator square on the shared generated endpoints. -/
def toGlobalRaw (C : Local D E ρ a α ha q) :
    PolynomialCandidateGlobalHom.Raw D E ρ lawD lawE a α ha q := by
  refine ⟨fun z => vertexEquiv D E ρ a z (C.val z), ?_⟩
  intro e
  let edgeC := fun r => SheafPolynomialChangeComparison.ofRawSquare
    ((C.val e.1).val r, (C.val e.2.1).val r) (C.property e r)
  exact polynomialCandidateDescendedComparison_shared_square
    (P.equation e.1) (P.equation e.2.1) (Q.equation (ρ.obj e.1)) (Q.equation (ρ.obj e.2.1))
    (P.rank e.1) (P.rank e.2.1) (Q.rank (ρ.obj e.1)) (Q.rank (ρ.obj e.2.1))
    (P.degree e.1).toSheaf (P.degree e.2.1).toSheaf
    (Q.degree (ρ.obj e.1)).toSheaf (Q.degree (ρ.obj e.2.1)).toSheaf
    cover (D.vertex e.1) (D.vertex e.2.1) (E.vertex (ρ.obj e.1)) (E.vertex (ρ.obj e.2.1))
    (P.interpretation e) (Q.interpretation (PolynomialCandidateGlobalHom.targetEdge ρ e))
    (α e.1) (α e.2.1) (ha e.1) (ha e.2.1) (q e)
    (D.edge e) (E.edge (PolynomialCandidateGlobalHom.targetEdge ρ e))
    (lawD.edge e) (lawE.edge (PolynomialCandidateGlobalHom.targetEdge ρ e)) edgeC
    (C.val e.1).property (C.val e.2.1).property

/-- Pulling an original generated edge and applying the inverse original counits recovers the entire original local H. -/
private theorem originalEdge_restrict {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {X : Scheme.{u}} {cover : FppfCover.{u,v} X}
    (D : PolynomialCandidateLocalDiagram P cover) (law : D.Laws) (e : P.shape.Edge) (r : cover.I₀) :
    SheafPolynomialChange.conjugateByModelIso
      (polynomialDescendedLocalModelIso (P.equation e.1) (P.rank e.1) (P.degree e.1).toSheaf cover (D.vertex e.1) r).symm
      (polynomialDescendedLocalModelIso (P.equation e.2.1) (P.rank e.2.1) (P.degree e.2.1).toSheaf cover (D.vertex e.2.1) r).symm
      ((D.descendedChange law e).pullback (cover.f r)) = D.edge e r := by
  have pulled : (D.descendedChange law e).pullback (cover.f r) =
      polynomialMixedNormalizedLocalChange (P.equation e.1) (P.equation e.2.1)
        (P.rank e.1) (P.rank e.2.1) (P.degree e.1).toSheaf (P.degree e.2.1).toSheaf
        cover (D.vertex e.1) (D.vertex e.2.1) (P.interpretation e) (D.edge e) r := by
    apply SheafPolynomialChange.ext
    funext s
    exact D.descendedChange_recovers law e r s
  rw [pulled]
  exact polynomialMixedNormalizedLocalChange_inverse
    (P.equation e.1) (P.equation e.2.1) (P.rank e.1) (P.rank e.2.1)
    (P.degree e.1).toSheaf (P.degree e.2.1).toSheaf cover (D.vertex e.1) (D.vertex e.2.1)
    (P.interpretation e) (D.edge e) r

/-- Every global original comparison reads to the same compatible local endpoint families and the full original local generator equations. -/
def toLocal (b : PolynomialCandidateGlobalHom.Raw D E ρ lawD lawE a α ha q) : Local D E ρ a α ha q := by
  refine ⟨fun z => (vertexEquiv D E ρ a z).symm (b.val z), ?_⟩
  intro e r
  let originalGlobal := SheafPolynomialChangeComparison.ofRawSquare (b.val e.1, b.val e.2.1) (b.property e)
  let pulled := originalGlobal.pullback (cover.f r)
  let originalLocal := SheafPolynomialChangeComparison.conjugateByModelIso
    (polynomialDescendedLocalModelIso (P.equation e.1) (P.rank e.1) (P.degree e.1).toSheaf cover (D.vertex e.1) r).symm
    (polynomialDescendedLocalModelIso (P.equation e.2.1) (P.rank e.2.1) (P.degree e.2.1).toSheaf cover (D.vertex e.2.1) r).symm
    (polynomialDescendedLocalModelIso (Q.equation (ρ.obj e.1)) (Q.rank (ρ.obj e.1)) (Q.degree (ρ.obj e.1)).toSheaf
      cover (E.vertex (ρ.obj e.1)) r).symm
    (polynomialDescendedLocalModelIso (Q.equation (ρ.obj e.2.1)) (Q.rank (ρ.obj e.2.1)) (Q.degree (ρ.obj e.2.1)).toSheaf
      cover (E.vertex (ρ.obj e.2.1)) r).symm pulled
  have square := originalLocal.rawSquare
  change SheafPolynomialRawComparisonSquare (α e.1) (α e.2.1) (ha e.1) (ha e.2.1)
    (SheafPolynomialChange.conjugateByModelIso
      (polynomialDescendedLocalModelIso (P.equation e.1) (P.rank e.1) (P.degree e.1).toSheaf cover (D.vertex e.1) r).symm
      (polynomialDescendedLocalModelIso (P.equation e.2.1) (P.rank e.2.1) (P.degree e.2.1).toSheaf cover (D.vertex e.2.1) r).symm
      ((D.descendedChange lawD e).pullback (cover.f r)))
    (SheafPolynomialChange.conjugateByModelIso
      (polynomialDescendedLocalModelIso (Q.equation (ρ.obj e.1)) (Q.rank (ρ.obj e.1)) (Q.degree (ρ.obj e.1)).toSheaf
        cover (E.vertex (ρ.obj e.1)) r).symm
      (polynomialDescendedLocalModelIso (Q.equation (ρ.obj e.2.1)) (Q.rank (ρ.obj e.2.1)) (Q.degree (ρ.obj e.2.1)).toSheaf
        cover (E.vertex (ρ.obj e.2.1)) r).symm
      ((E.descendedChange lawE (PolynomialCandidateGlobalHom.targetEdge ρ e)).pullback (cover.f r)))
    (q e) (((vertexEquiv D E ρ a e.1).symm (b.val e.1)).val r,
      ((vertexEquiv D E ρ a e.2.1).symm (b.val e.2.1)).val r) at square
  dsimp only [PolynomialCandidateGlobalHom.targetEdge] at square
  have targetRecovered :=
    originalEdge_restrict E lawE (PolynomialCandidateGlobalHom.targetEdge ρ e) r
  dsimp only [PolynomialCandidateGlobalHom.targetEdge] at targetRecovered
  rw [originalEdge_restrict D lawD e r, targetRecovered] at square
  exact square

/-- Reading the original glued local Hom returns that exact same local Hom, including all primitive endpoints and their inverses. -/
theorem toLocal_toGlobalRaw (C : Local D E ρ a α ha q) :
    toLocal D E ρ lawD lawE a α ha q (toGlobalRaw D E ρ lawD lawE a α ha q C) = C := by
  apply Subtype.ext
  funext z
  exact (vertexEquiv D E ρ a z).left_inv (C.val z)

/-- Gluing the actual reader of any original global Hom returns that entire global Hom. -/
theorem toGlobalRaw_toLocal (b : PolynomialCandidateGlobalHom.Raw D E ρ lawD lawE a α ha q) :
    toGlobalRaw D E ρ lawD lawE a α ha q (toLocal D E ρ lawD lawE a α ha q b) = b := by
  apply Subtype.ext
  funext z
  exact (vertexEquiv D E ρ a z).right_inv (b.val z)

/-- Descent and actual pullback/conjugation are inverse on the same original compatible local and global comparison Hom. -/
def rawHomDescentEquiv : Local D E ρ a α ha q ≃ PolynomialCandidateGlobalHom.Raw D E ρ lawD lawE a α ha q where
  toFun := toGlobalRaw D E ρ lawD lawE a α ha q
  invFun := toLocal D E ρ lawD lawE a α ha q
  left_inv := toLocal_toGlobalRaw D E ρ lawD lawE a α ha q
  right_inv := toGlobalRaw_toLocal D E ρ lawD lawE a α ha q

/-- The same compatible original local comparison Hom is equivalent to every actual whole Execution Hom in its original α/a/q fiber. -/
def wholeHomDescentEquiv : Local D E ρ a α ha q ≃ PolynomialCandidateGlobalHom.Whole D E ρ lawD lawE hTarget α :=
  (rawHomDescentEquiv D E ρ lawD lawE a α ha q).trans
    (PolynomialCandidateGlobalHom.homEquiv D E ρ lawD lawE hTarget a α ha q)

/-- Whole native evaluation followed by the actual original local reader recovers the entire local comparison datum. -/
theorem wholeHomDescentEquiv_left (C : Local D E ρ a α ha q) :
    (wholeHomDescentEquiv D E ρ lawD lawE hTarget a α ha q).symm
      ((wholeHomDescentEquiv D E ρ lawD lawE hTarget a α ha q) C) = C :=
  (wholeHomDescentEquiv D E ρ lawD lawE hTarget a α ha q).left_inv C

/-- The opposite reader/glue round trip returns every actual global whole comparison and all original labels. -/
theorem wholeHomDescentEquiv_right (f : PolynomialCandidateGlobalHom.Whole D E ρ lawD lawE hTarget α) :
    (wholeHomDescentEquiv D E ρ lawD lawE hTarget a α ha q)
      ((wholeHomDescentEquiv D E ρ lawD lawE hTarget a α ha q).symm f) = f :=
  (wholeHomDescentEquiv D E ρ lawD lawE hTarget a α ha q).right_inv f

end SHIGURE.ConstrainedChanges.PolynomialCandidateLocalGlobalHom
