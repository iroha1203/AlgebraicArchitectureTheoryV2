import Formal.SHIGURE.Part5.Transport.CompatibilityPathTheory

/-!
# 構成14.10c　実行圏の射を表す元の代表と同一視

## Implementation notes

固定する部分の各射が通る元の経路と、記録側の代表に至る導出を指定する。
元から同じ代表なら追加の導出は不要。制限後の理論射に関する条件は課さない。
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
/-- 経路の実行圏における像。 -/
def route (G : FiniteDiagramPresentation.{u}) {a b : G.Vertex} (p : Quiver.Path a b) :
    (⟨a⟩ : G.Execution) ⟶ ⟨b⟩ :=
  (CategoryTheory.Quotient.functor G.NamedRelation).map (X := a) (Y := b) p

/-- 商の各射は経路で表示できる。 -/
theorem route_exists (G : FiniteDiagramPresentation.{u}) {a b : G.Execution} (f : a ⟶ b) :
    ∃ p : Quiver.Path (show G.Vertex from a.as) (show G.Vertex from b.as), route G p = f := by
  let T := CategoryTheory.Quotient.functor G.NamedRelation
  exact ⟨T.preimage (X := a.as) (Y := b.as) f, T.map_preimage _⟩

/-- 共通の形の頂点を元の宣言の位置に戻す。 -/
def startAt {G : FiniteDiagramPresentation.{u}} (same : P.shape = G) (v : G.Execution) :
    P.shape.Vertex := cast (congrArg FiniteDiagramPresentation.Vertex same.symm) v.as

/-- 第7章の原始データ。固定部分で選んだ代表を元の経路に対応させる。 -/
structure Origin (A : Selection P) {G : FiniteDiagramPresentation.{u}} (same : P.shape = G)
    {v w : G.Execution} (f : v ⟶ w) {B E : PrimitivePresentation.{u}}
    (I : Interpretation B.theory E.theory) where
  /-- 元の経路。 -/
  path : Quiver.Path (startAt (P := P) same v) (startAt (P := P) same w)
  /-- その商での像。 -/
  realizes : HEq f (route P.shape path)
  /-- 同じ原始表示の上で読んだ固定部分の代表。 -/
  rep : Interpretation (diagramPresentation P (startAt (P := P) same v)).theory
    (diagramPresentation P (startAt (P := P) same w)).theory
  /-- 表示を揃える前と同じ代表。 -/
  original : HEq I rep
  /-- 元の経路の代表と同じか、指定した同一視の両方向の導出を保持している。 -/
  trees : rep = diagramInterpretation (storedPathInterpretation P path) ∨
    ∃ c : ComparisonWitness (P := diagramPresentation P (startAt (P := P) same v))
      (Q := diagramPresentation P (startAt (P := P) same w))
      rep (diagramInterpretation (storedPathInterpretation P path)),
      ComparisonSupported c (A.names (startAt (P := P) same v)) (A.names (startAt (P := P) same w))

/-- 指定した元の代表を使う場合、任意の長さの経路で対応が得られる。 -/
def from_path (A : Selection P) {v w : P.shape.Vertex} (p : Quiver.Path v w) :
    Origin A rfl (route P.shape p) (B := diagramPresentation P v) (E := diagramPresentation P w)
      (diagramInterpretation (storedPathInterpretation P p)) :=
  ⟨p,HEq.rfl,_,HEq.rfl,Or.inl rfl⟩

end SHIGURE.Transport.Constraint.Compatibility.Supported
