import Formal.SHIGURE.Part5.Transport.CoordinateTensor
import Formal.SHIGURE.Part5.Transport.ModeFixedDomain

/-!
# 構成14.4　指定部分加群と部分値の共役

## Implementation notes

入力テンソルの線形同型で指定部分加群を移す。逆同型による逆像を使えば
新しい定義域から古い定義域への写像が直接得られる。新しい部分値を
その上で定義し、順逆の線形写像族がともに図式の射であることを示す。
-/

open CategoryTheory Opposite
universe u j h
noncomputable section
namespace SHIGURE.Transport.Exact.DomainTest
open TensorRealization TensorDomainStructure

section
variable {k : Type u} [CommRing k] {S : Signature.{u}} (A : Diagrams k S)
  (Y : S.SortType → ModuleCat.{u} k) (t : ∀ s, A.carrier s ≃ₗ[k] Y s)

/-- 入力の各位置で同じ線形同型を適用する。 -/
def inputs (Γ : List S.SortType) :
    InputTensor k A.carrier Γ ≃ₗ[k] InputTensor k Y Γ :=
  PiTensorProduct.congr fun i : TensorPosition Γ => t i.1

/-- 関係と指定定義域は像を取り、部分値の入力を古い定義域へ戻す。 -/
def change : Diagrams k S where
  toTensorStructure := TensorTest.change A.toTensorStructure Y t
  rel r := (A.rel r).comap (inputs A Y t _).symm.toLinearMap
  dom p := (A.dom p).comap (inputs A Y t _).symm.toLinearMap
  partialValue p := (t _).toLinearMap.comp ((A.partialValue p).comp
    ((inputs A Y t _).symm.toLinearMap.submoduleComap (A.dom p)))

/-- 定義域の移動は線形同型による像に等しい。 -/
theorem domain_image (p : S.Partial) :
    (change A Y t).dom p = (A.dom p).map (inputs A Y t _).toLinearMap := by
  apply Submodule.ext
  intro y
  let e := inputs A Y t (S.partialArity p).inputs
  constructor
  · intro h
    exact ⟨e.symm y,h,e.apply_symm_apply y⟩
  · rintro ⟨x,h,rfl⟩
    change e.symm (e x) ∈ A.dom p
    rwa [e.symm_apply_apply]

/-- 線形同型の順方向での構造保存を全入力について検査する。 -/
def forward : A ⟶ change A Y t := by
  let i := TensorTest.changeIso A.toTensorStructure Y t
  have shift (Γ : List S.SortType) (D : Submodule k (InputTensor k A.carrier Γ)) (x : D) :
      inputMap i.hom Γ x ∈ D.comap (inputs A Y t Γ).symm.toLinearMap := by
    let e := inputs A Y t Γ
    change e.symm (e x.val) ∈ D
    rw [e.symm_apply_apply]
    exact x.property
  refine homOfLinearMaps i.hom (fun _ => shift _ _) (fun _ => shift _ _) ?_
  intro p x
  exact congrArg (fun y => t _ (A.partialValue p y))
    (Subtype.ext ((inputs A Y t _).symm_apply_apply x.val).symm)

/-- 逆方向でも部分値の可換式が成り立つ。 -/
def backward : change A Y t ⟶ A := by
  let i := TensorTest.changeIso A.toTensorStructure Y t
  refine homOfLinearMaps i.inv (fun _ x => x.property) (fun _ x => x.property) ?_
  intro p x
  exact (t _).symm_apply_apply (A.partialValue p
    ((inputs A Y t _).symm.toLinearMap.submoduleComap (A.dom p) x))

/-- 部分加群を含む元の図式の圏での同型。 -/
def changeIso : A ≅ change A Y t where
  hom := forward A Y t
  inv := backward A Y t
  hom_inv_id := hom_ext fun s => LinearMap.ext fun x => (t s).symm_apply_apply x
  inv_hom_id := hom_ext fun s => LinearMap.ext fun x => (t s).apply_symm_apply x

end

variable {k : Type u} [CommRing k] {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  (r : J ⥤ Base K) (L : ∀ a, TensorTest.Equations k (core (r.obj a).lang.P.signature))
  (d : PresentationData r L) {b : J}

/-- 原始評価と全域のテンソル式の両方に同型を適用して必須式を移す。 -/
def move (B : (models r L d).obj (op b))
    (x : Chart ((r.obj b).lang.embed.val.onSort ∘ (r.obj b).lang.coeff) B.obj.carrier) :
    (row r L d).FixedCoordinates (coefficients r L d) b B := by
  let u (s) := (x.t s).toLinearEquiv
  let i := changeIso B.obj x.Y u
  let j := TensorTest.changeIso (underlying B.obj.toTensorStructure) x.Y u
  let B' : (models r L d).obj (op b) := ⟨change B.obj x.Y u,⟨fun l =>
    Structure.law_holds_of_iso ((tensorDomainRead k _).mapIso i) (B.property.1 l),fun l =>
      (RealizationFamilies.TensorLaw.holds_iff_of_iso
        (((L b).law l).mapScalars (algebraMap k k)) j).mp (B.property.2 l)⟩⟩
  exact coordinates r L d (A := B) (B := B')
    (ObjectProperty.isoMk (valid r L b) i) (funext x.same) x.identity

/-- 再添字づけた各モデルで担体同型を選べば、随伴同値と標準射の比較に使える。 -/
def choices (N : I → ModuleCat.{u} k) {a : J} (e : a ≅ b)
    (c : ∀ Z : ((row r L d).fixedProjection (coefficients r L d) N).Fiber a,
      Chart ((r.obj b).lang.embed.val.onSort ∘ (r.obj b).lang.coeff)
        ((row r L d).renamed (coefficients r L d) N e Z).obj.carrier) :
    (row r L d).Changes (coefficients r L d) N e :=
  fun Z => move r L d (b := b) ((row r L d).renamed (coefficients r L d) N e Z) (c Z)

end SHIGURE.Transport.Exact.DomainTest
