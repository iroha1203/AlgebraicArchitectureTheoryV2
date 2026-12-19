import Formal.SHIGURE.Part5.Transport.CompatibilityWritten

/-!
# 構成14.10c　第8章の頂点表示を通る保持点

## Implementation notes

原始表示で比較し、法則の名前を外してから第8章の頂点等式に沿って元の位置へ戻す。
-/

open CategoryTheory SHIGURE
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
open SHIGURE.SemanticChanges.CompletionCandidates
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals
open DeclarationContext PolynomialTotalTerminals
open ContextFamilies
universe u v w
noncomputable section
namespace SHIGURE.Transport.Constraint.Compatibility.Supported
variable {J : Type v} [Category.{w} J] {R S : Type u} [CommRing R] [CommRing S]
open PolynomialIndexedPoints
/-- 等しい頂点に法則名を付けても点の移送は変わらない。 -/
theorem named_points {Y Z : TotalCategory (polynomialTotalSemantics R)} (h : Y = Z)
    (L : Type u) [CommRing L] [Algebra R L] x :
    PolynomialIndexedPoints.map L (eqToHom (congrArg named h)) x =
      PolynomialIndexedPoints.map L (eqToHom h) x := by
  subst Z
  simp only [eqToHom_refl, PolynomialIndexedPoints.map_id, id_eq]

variable {k : Type u} [CommRing k] [Algebra k R] {P : PolynomialDiagramSpec k}
  {v : P.shape.Vertex} {Q : PrimitivePresentation.{u}}
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]

/-- 宣言が同じとき、直接の制限と第8章の保持点の包含を実際の頂点の間で比較する。 -/
theorem vertex_link (x : SemanticDiagram P R) (U : DeclarationContext (diagramPresentation P v))
    {V : DeclarationContext Q} {A : NaturalModels R Q.theory}
    {Y Z : TotalCategory (polynomialTotalSemantics R)}
    (p : Q = diagramPresentation P v) (q : HEq V U) (e : ambient Q A = named Y)
    (r : Y = diagramTotalModel x v) (t : Z = contextSelectedTotalModel x U) :
    ∃ m : retained V A = Z, ∀ (L : Type u) [CommRing L] [Algebra R L] z,
      PolynomialIndexedPoints.map L (eqToHom r.symm)
        (contextPointsForget x U L (PolynomialIndexedPoints.map L (eqToHom t)
          (PolynomialIndexedPoints.map L (eqToHom m) z))) =
        PolynomialIndexedPoints.map L (eqToHom e) (inc V A L z) := by
  subst Y Z
  obtain ⟨a,ha⟩ := retained_match (B := (⟨_,diagramAmbientModel x v⟩ :
    NaturalModels R (diagramPresentation P v).theory)) p q e
  obtain ⟨d,hd⟩ := written U x
  refine ⟨a.trans d,?_⟩
  intro L _ _ z
  rw [← eqToHom_trans a d, PolynomialIndexedPoints.map_comp, Function.comp_apply, hd]
  simp only [eqToHom_refl, PolynomialIndexedPoints.map_id, id_eq]
  exact ha L z

end SHIGURE.Transport.Constraint.Compatibility.Supported
