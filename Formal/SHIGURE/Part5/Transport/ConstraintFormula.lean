import Formal.SHIGURE.Part5.Transport.ConstraintCoordinates
import Formal.SHIGURE.Part5.Transport.ConstraintMeaning

/-!
# 構成14.10c　座標を読む評価式と出力条件

## Implementation notes

第8章の端点の同定を残した記録で各原始座標を読む。組を作る演算と
各多項式の評価は一つの有限演算であり、輸送式を入力ごとに検査できる。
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

/-- 固定同定付き記録の一座標を離散値の関手として読む。 -/
def leaf (j : Fin n) : RecordEndpointFiber (meaning D R e) p a ⥤ Discrete R where
  obj x := Discrete.mk (read D o.coordinates x.fst.obj j)
  map f := eqToHom (congrArg Discrete.mk (o.fixed f.fst.hom j))

/-- 各座標の原始読み取りに有限個の多項式を適用した評価。 -/
def formula : Solution.Formula (RecordEndpointFiber (meaning D R e) p a) (Fin m → R) :=
  .node (A := fun _ : Fin n => R) (evaluate o.output) fun j => .leaf (leaf D e o p a j)

/-- 各座標からの評価が多項式組そのものになることの確認。 -/
theorem formula_eval (x : RecordEndpointFiber (meaning D R e) p a) :
    (formula D e o p a).eval x = evaluate o.output (read D o.coordinates x.fst.obj) := rfl

/-- 原始式と出力の演算の可換式から、両端の同定付き記録の評価を運ぶ。 -/
theorem respects (b : R →ₐ[k] S) : Solution.Formula.Respects
    ((reading D b).marked (totalFunctor b.toRingHom) (endpoints D e b) p a)
    (formula D e o p a)
    (formula D e o p ((totalFunctor b.toRingHom).core.obj a)) (values b.toRingHom) :=
  .node (fun _ => b) (fun j => .leaf fun x => read_map D b o.coordinates x.fst.obj j)
    (evaluate_map b o.output)

end SHIGURE.Transport.Constraint
