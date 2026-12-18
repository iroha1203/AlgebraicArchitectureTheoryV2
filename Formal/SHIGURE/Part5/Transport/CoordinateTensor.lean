import Formal.SHIGURE.Part2.Families.SchemeLawLocality
import Formal.SHIGURE.Part2.Tensor.CoefficientCoherence
import Formal.SHIGURE.Part5.Transport.ModeFixedTensor
import Formal.SHIGURE.Part5.Transport.CoordinateTransport

/-!
# 構成14.4　線形同型によるテンソル実現の座標変更

## Implementation notes

各入力に逆同型を合成して多重線形写像を作り直す。線形同型の族は
この構造を保つので、任意のテンソル式の評価との整合を使って
全ての必須 Law を移せる。原始演算が元と同じであることは要求しない。
-/

open CategoryTheory Opposite
open SHIGURE.SemanticChanges.TensorTheory SHIGURE.TensorRealization
universe u j h
noncomputable section
namespace SHIGURE.Transport.Exact.TensorTest

section
variable {R : Type u} [CommRing R] {S : Signature.{u}}
  (A : TensorStructure R S) (Y : S.SortType → ModuleCat.{u} R)
  (t : ∀ s, A.carrier s ≃ₗ[R] Y s)

/-- 全域演算と量の共役。 -/
def change : TensorStructure R S where
  carrier := Y
  total f := (t _).toLinearMap.compMultilinearMap
    ((A.total f).compLinearMap fun i => (t i.1).symm.toLinearMap)
  quantity q := (t _).toLinearMap.compMultilinearMap
    ((A.quantity q).compLinearMap fun i => (t i.1).symm.toLinearMap)

/-- 指定した線形同型そのものが原始構造を保つ。 -/
def forward : A ⟶ change A Y t where
  onSort s := (t s).toLinearMap
  preservesTotal f xs := by
    change t _ (A.total f xs) = t _ (A.total f (fun i => (t i.1).symm (t i.1 (xs i))))
    simp only [LinearEquiv.symm_apply_apply]
  preservesQuantity q xs := by
    change t _ (A.quantity q xs) = t _ (A.quantity q (fun i => (t i.1).symm (t i.1 (xs i))))
    simp only [LinearEquiv.symm_apply_apply]

/-- テンソル構造の同型。 -/
def changeIso : A ≅ change A Y t :=
  structureIsoOfCarrierEquiv (forward A Y t) t fun _ => rfl

end

variable {k : Type u} [CommRing k] {P : Presentation k}
  {R : CommAlgCat.{u} k} (A : Models P R)
  (Y : P.signature.SortType → ModuleCat.{u} R)
  (t : ∀ s, A.obj.carrier s ≃ₗ[R] Y s)

/-- 指定した担体上で必須テンソル式を満たすモデル。 -/
def model : Models P R :=
  ⟨change A.obj Y t,fun i =>
    (RealizationFamilies.TensorLaw.holds_iff_of_iso ((P.law i).mapScalars (algebraMap k R))
      (changeIso A.obj Y t)).mp (A.property i)⟩

/-- Law モデルの同型も指定した線形同型で与えられる。 -/
def modelIso : A ≅ model A Y t :=
  ObjectProperty.isoMk (modelsProperty P R) (changeIso A.obj Y t)

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  (r : J ⥤ Base K) (L : ∀ a, Equations k (r.obj a).lang.P.signature)
  (d : PresentationData r L) (R : CommAlgCat.{u} k) {b : J}

/-- 正の式とテンソル式の全てを満たす実現に共役を施す。 -/
def move (B : (models r L d R).obj (op b))
    (x : Chart ((r.obj b).lang.embed.val.onSort ∘ (r.obj b).lang.coeff) B.obj.obj.carrier) :
    (row r L d R).FixedCoordinates (coefficients r L d R) b B := by
  let u (s) := (x.t s).toLinearEquiv
  let i := modelIso (P := (L b).presentation) (R := R) B.obj x.Y u
  let B' : (models r L d R).obj (op b) :=
    ⟨model (P := (L b).presentation) (R := R) B.obj x.Y u,fun l =>
      Structure.law_holds_of_iso ((tensorRead (L b).presentation R).mapIso i) (B.property l)⟩
  exact coordinates r L d R (A := B) (B := B')
    (ObjectProperty.isoMk (valid r L R b) i) (funext x.same) x.identity

/-- 再添字づけた各モデルで担体同型を選べば、随伴同値と標準射の比較に使える。 -/
def choices (N : I → ModuleCat.{u} R) {a : J} (e : a ≅ b)
    (c : ∀ Z : ((row r L d R).fixedProjection (coefficients r L d R) N).Fiber a,
      Chart ((r.obj b).lang.embed.val.onSort ∘ (r.obj b).lang.coeff)
        ((row r L d R).renamed (coefficients r L d R) N e Z).obj.obj.carrier) :
    (row r L d R).Changes (coefficients r L d R) N e :=
  fun Z => move r L d R (b := b) ((row r L d R).renamed (coefficients r L d R) N e Z) (c Z)

end SHIGURE.Transport.Exact.TensorTest
