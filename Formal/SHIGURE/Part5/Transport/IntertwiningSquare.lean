import Formal.SHIGURE.Part5.Transport.IntertwiningChart

/-!
# 構成14.10c　状態行列の可換式と全体圏の正方形

## Implementation notes

理論の正方形は翻訳添字の指定による。残る状態の可換式は許容モデルの
全ベクトルで照合するため、いずれの向きにも平坦性や単射性を必要としない。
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
open PolynomialIndexedBasisReindex PolynomialIndexedMatrixComparisons
open PolynomialTotalTerminals PolynomialIndexedNativeComparisons
namespace Intertwining
variable {D : Input k} [Algebra k R]
variable {x y : Record D R} {f : Label D R x.1 y.1}

/-- 辺の正方形を、同一の原始比較による全ベクトルの可換式で判定する。 -/
theorem square_iff (f : Label D R x.1 y.1)
    (g : ∀ v, node x v ⟶ node y v)
    (base : ∀ v, (g v).base = D.original.theory.map f.arrow v)
    (hg : ∀ v (K : Type u) [CommRing K] [Algebra R K], act f v K = readHom (g v) K)
    (e : D.shape.Edge) :
    (∀ (K : Type u) [CommRing K] [Algebra R K] (p : Point D x.1 e.1 K),
      step (underlying y) e K (act f e.1 K p) =
        act f e.2.1 K (step (underlying x) e K p)) ↔
    g e.1 ≫ path y e = path x e ≫ g e.2.1 := by
  constructor
  · intro h
    apply readHom_ext
    · change (g e.1).base ≫ (path y e).base = (path x e).base ≫ (g e.2.1).base
      rw [base,base]
      have he (z : Record D R) : (path z e).base =
          theoryEdgeAtShape (D.spec z.1) D.shape (D.same z.1) e :=
        edgeAtShape_base _ _ _ _ _
      rw [he,he]
      exact D.original.theory.square f.arrow e
    intro K _ _
    rw [readHom_comp,readHom_comp,← hg,← hg,← step_eq,← step_eq]
    exact funext (h K)
  · intro h K _ _ p
    have eq := congrArg (fun a : node x e.1 ⟶ node y e.2.1 => readHom a K) h
    change readHom (g e.1 ≫ path y e) K = readHom (path x e ≫ g e.2.1) K at eq
    rw [readHom_comp,readHom_comp,← hg,← hg,← step_eq,← step_eq] at eq
    exact congrFun eq p


end Intertwining
end SHIGURE.Transport.Constraint
