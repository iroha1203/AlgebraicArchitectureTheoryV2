import Formal.SHIGURE.Part5.Transport.ConstraintExecution
import Formal.SHIGURE.Part5.Transport.ConstraintVertex

/-!
# 構成14.10c　実行図式の係数変更

## Implementation notes

同じ頂点の標準比較を、その頂点に接続する全ての辺で使う。
生成辺上の正方形から、関係を課した後の任意の経路の正方形を得る。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
variable [Algebra k R] [Algebra k S] [Algebra k U] (D : Input k)

open PolynomialTotalTerminals

variable (b : R →ₐ[k] S)

/-- 翻訳添字を保つ第8章の意味側の係数変更。 -/
def move : Native D R ⥤ Native D S :=
  indexedSemanticCoefficientFunctor D.spec D.shape D.same D.original b

/-- 実行図式全体の係数変更を与える頂点比較。 -/
def diagramChange (x : Native D R) :
    diagram D ((move D b).obj x) ≅ diagram D x ⋙ totalFunctor b.toRingHom := by
  refine executionComparisonOfGenerators D.shape.NamedRelation _ _
    (fun v => eqToIso (vertexEquality D.spec D.shape D.same b x v)) ?_
  intro v w g
  let e : D.shape.Edge := ⟨v,w,g⟩
  let y := (move D b).obj x
  change (run _ _ _ y.2).map ((CategoryTheory.Quotient.functor D.shape.NamedRelation).map
      e.2.2.toPath) ≫ eqToHom (vertexEquality D.spec D.shape D.same b x e.2.1) =
    eqToHom (vertexEquality D.spec D.shape D.same b x e.1) ≫ (totalFunctor b.toRingHom).map
      ((run _ _ _ x.2).map ((CategoryTheory.Quotient.functor D.shape.NamedRelation).map e.2.2.toPath))
  rw [run_generator, run_generator]
  exact (edgeEquality D.spec D.shape D.same b x e).symm

/-- 全ての比較射における実行図式の係数比較の自然性。 -/
def diagramNatural :
    move D b ⋙ diagrams D S ≅ diagrams D R ⋙
      (CategoryTheory.Functor.whiskeringRight D.shape.Execution _ _).obj
        (totalFunctor b.toRingHom) := by
  refine NatIso.ofComponents (diagramChange D b) ?_
  intro x y γ
  exact NatTrans.ext (funext fun v => vertex_naturality D b γ v.as)

end SHIGURE.Transport.Constraint
