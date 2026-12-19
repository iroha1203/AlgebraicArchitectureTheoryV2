import Formal.SHIGURE.Part5.Transport.CompatibilityOrigin

/-!
# 構成14.10c　原始代表の対応から実際の理論射を回収する

## Implementation notes

構成7.5で指定された同一視を制限する。商の元の等式だけではなく、選んだ導出に対して支持を使う。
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
open Restriction PolynomialIndexedNativeComparisons
variable {k : Type u} [CommRing k] [Algebra k R] {P : PolynomialDiagramSpec k}
/-- 指定した経路圏の関手の等式を任意の経路で読む。 -/
theorem path_map {A : Type*} [Category A] {F G : J ⥤ A}
    (e : F = G) {i j : J} (f : i ⟶ j) : HEq (F.map f) (G.map f) := by
  subst G
  rfl

variable {B E : PrimitivePresentation.{u}}
  [IsEmpty B.signature.Rel] [IsEmpty B.signature.Partial]
  [IsEmpty E.signature.Rel] [IsEmpty E.signature.Partial]
  {U : DeclarationContext B} {V : DeclarationContext E}
  {I : Interpretation B.theory E.theory}

/-- 原始経路の代表に対する同一視を保持した場合も同じ商の射を得る。 -/
theorem supported_eq (H : Interpretation B.theory E.theory)
    (s : RepresentativeSupported I U V) (t : RepresentativeSupported H U V)
    (h : I = H ∨ ∃ w : ComparisonWitness (P := B) (Q := E) I H, ComparisonSupported w U V) :
    (ObjectProperty.homMk (Theory.ofInterpretation s.restrictedInterpretation) :
      keptTheory U ⟶ keptTheory V) =
      ObjectProperty.homMk (Theory.ofInterpretation t.restrictedInterpretation) := by
  rcases h with rfl | ⟨w,hw⟩
  · rfl
  exact ObjectProperty.hom_ext _ (Quotient.sound (w.restrict_equivalent s t hw))

/-- 固定する部分の一つの射の上で、制限後の理論射を指定した経路と支持から決める。 -/
theorem origin_map (A : Selection P) (y : SemanticDiagram A.spec R)
    {G : FiniteDiagramPresentation.{u}} (same : P.shape = G)
    {v w : G.Execution} (f : v ⟶ w)
    (p : B = diagramPresentation P (startAt (P := P) same v))
    (q : E = diagramPresentation P (startAt (P := P) same w))
    (a : HEq U (A.names (startAt (P := P) same v)))
    (b : HEq V (A.names (startAt (P := P) same w)))
    (s : RepresentativeSupported I U V) (o : Origin A same f (B := B) (E := E) I) :
    HEq (ObjectProperty.homMk (Theory.ofInterpretation s.restrictedInterpretation) :
      keptTheory U ⟶ keptTheory V) ((run A.spec G same y).map f).base := by
  subst G B E
  obtain rfl := eq_of_heq a
  obtain rfl := eq_of_heq b
  rcases o with ⟨path,z,H,c,h⟩
  obtain rfl := eq_of_heq c
  have hf : f = route P.shape path := eq_of_heq z
  subst f
  have d := supported_eq _ s (A.closed.representative path) h
  exact (heq_of_eq d).trans (path_map (path_theory A y)
    (i := v.as) (j := w.as) path)

end SHIGURE.Transport.Constraint.Compatibility.Supported
