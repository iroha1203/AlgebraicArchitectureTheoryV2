import Formal.SHIGURE.Part5.Transport.ConstraintFormula

/-!
# 構成14.10c　係数変更による条件付き解族の輸送

## Implementation notes

選んだ生成辺の始域・終域それぞれで、同じ規則の写像を二段のファイバーに適用する。
記録とその比較の作用は第8章の行列計算に帰着する。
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
variable {m n : ℕ} (e : D.shape.Edge) (o : Observation D n m) (p : EndpointChoice)
    (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics R)))
    (V : Region k m) (b : R →ₐ[k] S)

/-- 固定端と多項式の評価条件を課した解族。 -/
abbrev Sol := Solution.Fiber (formula D e o p a) (V.locus R)

/-- 定理14.10 を多項式の係数変更に適用した関手。 -/
def solutions : Sol D e o p a V ⥤ Sol D e o p ((totalFunctor b.toRingHom).core.obj a) V :=
  (reading D b).solutions (totalFunctor b.toRingHom) (endpoints D e b) p a
    (respects D e o p a b) (V.maps b)

/-- 記録、固定端同定と評価値が同時に輸送される。 -/
theorem solutions_obj (x : Sol D e o p a V) :
    ((solutions D e o p a V b).obj x).fst.fst.obj = (change D b).onData none x.fst.fst.obj ∧
    ((solutions D e o p a V b).obj x).fst.iso =
      ((reading D b).endpoint (totalFunctor b.toRingHom) (endpoints D e b) p).app x.fst.fst ≪≫
        (totalFunctor b.toRingHom).core.mapIso x.fst.iso ∧
    ((solutions D e o p a V b).obj x).snd.as.val = values b.toRingHom x.snd.as.val :=
  (reading D b).solutions_obj (totalFunctor b.toRingHom) (endpoints D e b) p a
    (respects D e o p a b) (V.maps b) x

/-- 任意の解の比較は元の行列比較と同じ関手で移る。 -/
theorem solutions_map {x y : Sol D e o p a V} (h : x ⟶ y) :
    ((solutions D e o p a V b).map h).fst.fst.hom = (send D b).map h.fst.fst.hom :=
  (reading D b).solutions_map (totalFunctor b.toRingHom) (endpoints D e b) p a
    (respects D e o p a b) (V.maps b) h

end SHIGURE.Transport.Constraint
