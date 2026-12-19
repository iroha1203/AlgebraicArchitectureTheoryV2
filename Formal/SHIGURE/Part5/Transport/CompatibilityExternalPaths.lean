import Formal.SHIGURE.Part5.Transport.CompatibilityContext

/-!
# 構成14.10c　実行圏の全ての射に沿う理論比較と点の制限

## Implementation notes

固定する部分図式の射は生成辺の合成にもなりうる。理論の比較と各代数上の点の
包含を別々に実行圏へ延長し、固定部分に含まれない頂点での状態同型を要求せずに済ませる。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals DeclarationContext PolynomialTotalTerminals
open Restriction PolynomialIndexedNativeComparisons
namespace Compatibility.External
variable [Algebra k R] [Algebra k S]
variable {D : Input k} (C : Plan D)

/-- 実行圏への延長に使う補題。生成辺の可換式だけで商の全ての射の可換式が従う。 -/
private theorem by_generators {Q : Type*} [Quiver Q] {B : Type*} [Category B]
    (r : HomRel (Paths Q)) (F G : CategoryTheory.Quotient r ⥤ B)
    (a : ∀ v : Q, F.obj ((CategoryTheory.Quotient.functor r).obj v) ⟶
      G.obj ((CategoryTheory.Quotient.functor r).obj v))
    (gen : ∀ {v w : Q} (g : v ⟶ w),
       F.map ((CategoryTheory.Quotient.functor r).map g.toPath) ≫ a w =
         a v ≫ G.map ((CategoryTheory.Quotient.functor r).map g.toPath))
    {v w : CategoryTheory.Quotient r} (f : v ⟶ w) :
    F.map f ≫ a w.as = a v.as ≫ G.map f := by
  let t : F ⟶ G := CategoryTheory.Quotient.natTransLift r
    (Paths.liftNatTrans (F := CategoryTheory.Quotient.functor r ⋙ F)
      (G := CategoryTheory.Quotient.functor r ⋙ G) a (fun {_ _} g => gen g))
  exact t.naturality f

/-- 定義8.5 の共通の翻訳比較は全ての実行経路の理論射と可換である。 -/
theorem theory_path (D : Input k) (x y : Native D R) (φ : x.1 ⟶ y.1)
    {v w : D.shape.Execution} (f : v ⟶ w) :
    ((diagram D x).map f).base ≫ D.original.theory.map φ w.as =
      D.original.theory.map φ v.as ≫ ((diagram D y).map f).base := by
  let p := Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R)
  refine by_generators D.shape.NamedRelation (diagram D x ⋙ p) (diagram D y ⋙ p)
    (D.original.theory.map φ) ?_ f
  intro v w g
  let e : D.shape.Edge := ⟨v,w,g⟩
  let h := (CategoryTheory.Quotient.functor D.shape.NamedRelation).map e.2.2.toPath
  change ((run _ _ _ x.2).map h).base ≫ D.original.theory.map φ e.2.1 =
    D.original.theory.map φ e.1 ≫ ((run _ _ _ y.2).map h).base
  dsimp only [h]
  rw [run_generator, run_generator, edgeAtShape_base, edgeAtShape_base]
  exact (D.original.theory.square φ e).symm

variable (x : Native D R) (L : Type u) [CommRing L] [Algebra R L]

/-- 第8章の保持点から元の図式の点への包含。定義8.5 の支持を用いる。 -/
def includePoint (v : D.shape.Execution) :
    PolynomialIndexedPoints.Points L ((diagram (smaller C) ((narrow C R).obj x)).obj v) →
      PolynomialIndexedPoints.Points L ((diagram D x).obj v) :=
  indexedContextPointsForget D.spec D.shape D.same
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) x L v.as

/-- 制限した同定の自然性の検査に使う。各代数で保持点の包含は単射。 -/
theorem includePoint_injective (v : D.shape.Execution) :
    Function.Injective (includePoint C x L v) :=
  indexedContextPointsForget_injective D.spec D.shape D.same
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) x L v.as

/-- 設定14.9(4) の固定図式の制限に使う、任意の実行経路に沿う点の可換式。 -/
theorem includePoint_path {v w : D.shape.Execution} (f : v ⟶ w)
    (a : PolynomialIndexedPoints.Points L ((diagram (smaller C) ((narrow C R).obj x)).obj v)) :
    includePoint C x L w
        (PolynomialIndexedPoints.map L ((diagram (smaller C) ((narrow C R).obj x)).map f) a) =
      PolynomialIndexedPoints.map L ((diagram D x).map f) (includePoint C x L v a) := by
  let p := PolynomialIndexedPoints.functor (R := R) L
  have t := by_generators D.shape.NamedRelation (diagram (smaller C) ((narrow C R).obj x) ⋙ p)
    (diagram D x ⋙ p) (fun v => includePoint C x L ⟨v⟩) (by
      intro v w g
      funext z
      let e : D.shape.Edge := ⟨v,w,g⟩
      let h := (CategoryTheory.Quotient.functor D.shape.NamedRelation).map e.2.2.toPath
      change includePoint C x L ⟨w⟩ (PolynomialIndexedPoints.map L
        ((run _ D.shape _ ((narrow C R).obj x).2).map h) z) =
        PolynomialIndexedPoints.map L ((run _ _ _ x.2).map h) (includePoint C x L ⟨v⟩ z)
      dsimp only [h]
      rw [run_generator, run_generator]
      exact indexedContextEdge_points D.spec D.shape D.same
        (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
        (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
        (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
        (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) x L e z) f
  exact congrFun t a

end Compatibility.External
end SHIGURE.Transport.Constraint
