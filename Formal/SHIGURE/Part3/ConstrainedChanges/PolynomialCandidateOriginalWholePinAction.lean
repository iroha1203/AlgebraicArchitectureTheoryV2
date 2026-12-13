import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeBoundedPin
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalIndexedWholeFiber

/-! # Transfer of the actual pin equation through whole shape alignment -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointPairwise PolynomialCandidateIndexedExecution PolynomialIndexedOriginalDiagrams

variable {X : Scheme.{u}} (M : X.Modules)

/-- Equality of whole native vertex components transfers the very same
pin preservation equation through its actual endpoint identifications. -/
theorem map_eq_iff_of_vertex_transport
    {A B A' B' : TotalCategory (sheafPolynomialDiagramSemantics X)}
    (ha : A = A') (hb : B = B') (f : A ≅ B) (g : A' ≅ B')
    (same : HEq f g) (p : Points M A') (q : Points M B') :
    map M f.hom (ha.symm ▸ p) = (hb.symm ▸ q) ↔ map M g.hom p = q := by
  cases ha
  cases hb
  cases same
  rfl

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} (J : OriginalTheoryIndex P S same)
    {i j : I} (φ : i ⟶ j)
    {T : Over (Spec (.of k))} {C E : FppfCover.{u,u} T.left}
    (D : RawPairwiseGL (P i) T C) (F : RawPairwiseGL (P j) T E)

local notation "shape" => Eq.trans (same i) (Eq.symm (same j))
local notation "a" => originalIndexVertexInterpretation J φ
local notation "α" => originalIndexVertexTheoryIso J φ
local notation "ha" => originalIndexVertexInterpretation_arrow J φ
local notation "lawD" => D.originalPointLocalLaws
local notation "lawF" => F.originalPointLocalLaws
local notation "hTarget" => polynomialCandidateTargetRelations_of_commonShape shape F.localDiagram lawF

variable
    (W : OriginalWholeAtIndex J φ D F)
    (z : (P i).shape.Vertex) (s : ((P i).signature z).SortType)
    (K : T.left.Modules)
    (p : K ⟶ (D.globalModel z).str.carrier s)

/-- Pass the original vertex to the quotient by named relations to evaluate the Definition 8.5 pin
action. -/
private abbrev atOriginal := (Quotient.functor (P i).shape.NamedRelation).obj z

/-- Read the sort maps acting on Definition 8.5 pins from the whole comparison over the specified
index arrow. -/
private abbrev endpoint :
    SheafPolynomialEndpointIso (a z) (D.globalModel z)
      (F.globalModel (comparedVertex (same := same) (j := j) z)) :=
  PolynomialCandidateGlobalHom.readEndpoint (coverD := C) (coverE := E) D.localDiagram F.localDiagram
    (PolynomialCandidateCommonShape.quiverOfEq shape) lawD lawF hTarget a α ha W z

/-- The whole original comparison acts on each original pin exactly by
the module map of its same whole endpoint reader. -/
theorem originalWholePinAction :
    map K (W.val.hom.app (atOriginal z)) ⟨s, p⟩ =
      ⟨(a z).onSort s, p ≫ ((endpoint J φ D F W z).onSort s).hom⟩ := by
  have read := PolynomialCandidateGlobalHom.readEndpoint_spec (coverD := C) (coverE := E)
    D.localDiagram F.localDiagram (PolynomialCandidateCommonShape.quiverOfEq shape) lawD lawF hTarget a α ha W z
  have forwards : (boundedModeEndpoint (a z) (α z) (ha z) (D.globalModel z)
      (F.globalModel (comparedVertex (same := same) (j := j) z)) (endpoint J φ D F W z)).toHom =
      W.val.hom.app (atOriginal z) :=
    (congrArg (fun e => e.toHom) read).trans
      (totalEndpointIso_ofIso_toHom (sheafPolynomialDiagramSemantics T.left) (W.val.app (atOriginal z)))
  rw [← forwards]
  exact map_boundedModeEndpoint (D.globalModel z)
    (F.globalModel (comparedVertex (same := same) (j := j) z)) (a z) (α z) (ha z)
    (endpoint J φ D F W z) s p

end SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins
