import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialSharedCarrierReplacement
import Formal.SHIGURE.Part5.Transport.ModeFixedPolynomial
import Formal.SHIGURE.Part5.Transport.CoordinateTransport

/-!
# 構成14.4・定理14.5　加群層の同型による多項式実現の座標変更

## Implementation notes

指定されたテスト上の点の同型だけでは他のテストでの Law を移せない。
そこで第7章の `replaceCarrierModelIso` で各原始操作と量を加群層の同型で
共役し、指定されたテストで読む前に係数の恒等性を `Chart.identity` から得る。
この構成は各担体の階数を保ち、次数の上限を別に選ぶ必要がない。
-/

open AlgebraicGeometry CategoryTheory Opposite
open SHIGURE.PolynomialRealizations SHIGURE.PolynomialRealizations.LocallyFreePolynomialModels
universe u j h
noncomputable section
namespace SHIGURE.Transport.Exact.PolynomialTest

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  (r : J ⥤ Base K)
  [∀ a, IsEmpty (r.obj a).lang.P.theory.signature.Rel]
  [∀ a, IsEmpty (r.obj a).lang.P.theory.signature.Partial]
  {X : Scheme.{u}} (W : Scheme.{u}) (q : W ⟶ X) {b : J}
  (A : (models r X).obj (op b))
  (x : Chart ((r.obj b).lang.embed.val.onSort ∘ (r.obj b).lang.coeff) A.str.carrier)

/-- 構成14.4 の係数を固定する座標から、有限局所自由多項式実現の同型を作る。 -/
def move : (row r W q).FixedCoordinates (coefficients r X) b A :=
  coordinates r X W q (b := b) (A := A)
    (B := replaceCarrierModel (X := X) (T := (r.obj b).lang.P.theory) A x.Y x.t)
    (replaceCarrierModelIso (X := X) (T := (r.obj b).lang.P.theory) A x.Y x.t)
    (funext x.same) x.identity

/-- 構成14.4 の `move` が各 sort に用いる射は指定された加群層の同型の順写像。 -/
theorem move_hom_onSort (s : (r.obj b).lang.P.theory.signature.SortType) :
    (move r W q A x).iso.hom.onSort s = (x.t s).hom := rfl

/-- `move` は各 sort に指定した層を採用し、元の有限局所自由階数を保つ。 -/
theorem move_rank (s : (r.obj b).lang.P.theory.signature.SortType) :
    (move r W q A x).obj.str.carrier s = x.Y s ∧
      (move r W q A x).obj.1 s = A.1 s ∧
      SchemeDescent.IsFiniteLocallyFreeOfRank (x.Y s) (A.1 s) :=
  ⟨rfl, rfl, (A.2.property.1 s).ofIso (x.t s)⟩

/-- 定理14.5 の必須 Law は、座標変更後も任意のテスト射で成立する。 -/
theorem move_laws (V : Scheme.{u}) (p : V ⟶ X) :
    (r.obj b).lang.P.theory.Holds ((move r W q A x).obj.toModel V p).obj :=
  fun i => Structure.law_holds_of_iso (A.str.transportTestStructureIso x.Y x.t V p)
    ((A.toModel V p).property i)

/-- 再添字づけた各モデルで担体同型を選べば、随伴同値と標準射の比較に使える。 -/
def choices (N : I → X.Modules) {a : J} (e : a ≅ b)
    (c : ∀ Z : ((row r W q).fixedProjection (coefficients r X) N).Fiber a,
      Chart ((r.obj b).lang.embed.val.onSort ∘ (r.obj b).lang.coeff)
        ((row r W q).renamed (coefficients r X) N e Z).str.carrier) :
    (row r W q).Changes (coefficients r X) N e :=
  fun Z => move r W q (b := b) ((row r W q).renamed (coefficients r X) N e Z) (c Z)

end SHIGURE.Transport.Exact.PolynomialTest
