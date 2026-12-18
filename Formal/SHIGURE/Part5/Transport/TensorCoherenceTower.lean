import Formal.SHIGURE.Part5.Transport.TensorCoherence
import Formal.SHIGURE.Part2.Tensor.DomainUnit

/-!
# 定理14.2　単一の係数変更に関する部分操作の単位・合成比較

## Implementation notes

第7章の指定定義域の塔の計算を、係数変更を指定した場合に行う。中間の像への
全射を再びテンソルすると全射なので、最終係数での単射性から中間の像の包含の
単射性も従う。関係の像の比較はこの単射性に依存しない。入力の比較には第4章の
`structureScalarTower` と同じ線形同型を使う。
-/

open CategoryTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport
open TensorRealization TensorDomainStructure SemanticChanges.TensorTheory

variable {k R S K : Type u} [CommRing k] [CommRing R] [CommRing S] {T : Signature.{u}}

section Unit

/-- 定理14.2 の単位条件では、任意の指定部分加群の包含は単射性を保つ。 -/
theorem tensor_unit_injective (A : Diagrams k T) (p : T.Partial) :
    Function.Injective ((A.dom p).subtype.baseChange k) := by
  intro x y h
  apply scalarUnit.injective
  apply Subtype.ext
  exact ((DFunLike.congr_fun (scalarUnit_natural (A.dom p).subtype) x).symm.trans
    (congrArg scalarUnit h)).trans (DFunLike.congr_fun (scalarUnit_natural (A.dom p).subtype) y)

/-- 指定定義域の部分操作に対する係数単位の計算。 -/
private theorem tensor_unit_value {M : K → ModuleCat.{u} k} {Γ : List K}
    {V : Type u} [AddCommGroup V] [Module k V] (D : Submodule k (InputTensor k M Γ))
    (v : D →ₗ[k] V) (h : Function.Injective (D.subtype.baseChange k)) (x : extendedDomain k D.subtype) :
    scalarUnit (tensorPartialAt k D v h x) = v (unitSubmodule D x) := by
  obtain ⟨d, hd⟩ := x.property
  have dom : unitSubmodule D x = scalarUnit d := by
    apply Subtype.ext
    change unitInputEquiv x.val = _
    rw [← hd]
    change ((PiTensorProduct.map (fun i : TensorPosition Γ => (scalarUnit (k := k) (M := M i.1)).toLinearMap)).comp
      ((inputTensorBaseChange k M k Γ).toLinearMap.comp (D.subtype.baseChange k))) d = _
    rw [← LinearMap.comp_assoc, inputTensorBaseChange_scalarUnit, scalarUnit_natural]
    rfl
  rw [dom, tensorPartialAt_apply D v h x d hd]
  exact DFunLike.congr_fun (scalarUnit_natural v) d

/-- 定理14.2。任意の指定定義域をもつ図式の係数単位同型。 -/
def tensorUnitAt (A : Diagrams k T) :
    (show Diagrams k T from extendTensorAt k A (tensor_unit_injective A)) ≅ A := by
  let E : Diagrams k T := extendTensorAt k A (tensor_unit_injective A)
  let e := structureScalarUnit A.toTensorStructure
  have forwardRel (r : T.Rel) (x : E.rel r) : inputMap e.hom (T.relInputs r) x.val ∈ A.rel r :=
    (unitSubmodule (A.rel r) x).property
  have forwardDom (p : T.Partial) (x : E.dom p) : inputMap e.hom (T.partialArity p).inputs x.val ∈ A.dom p :=
    (unitSubmodule (A.dom p) x).property
  have backwardRel (r : T.Rel) (x : A.rel r) : inputMap e.inv (T.relInputs r) x.val ∈ E.rel r :=
    ((unitSubmodule (A.rel r)).symm x).property
  have backwardDom (p : T.Partial) (x : A.dom p) : inputMap e.inv (T.partialArity p).inputs x.val ∈ E.dom p :=
    ((unitSubmodule (A.dom p)).symm x).property
  have backwardValue (p : T.Partial) (x : A.dom p) :
      e.inv.onSort _ (A.partialValue p x) = E.partialValue p (factorThrough (inputMap e.inv _) (backwardDom p) x) := by
    apply scalarUnit.injective
    change scalarUnit (scalarUnit.symm (A.partialValue p x)) =
      scalarUnit (E.partialValue p ((unitSubmodule (A.dom p)).symm x))
    rw [LinearEquiv.apply_symm_apply]
    have h := tensor_unit_value (A.dom p) (A.partialValue p) (tensor_unit_injective A p)
      ((unitSubmodule (A.dom p)).symm x)
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm
  refine ⟨homOfLinearMaps e.hom forwardRel forwardDom
    (fun p => tensor_unit_value (A.dom p) (A.partialValue p) (tensor_unit_injective A p)),
    homOfLinearMaps e.inv backwardRel backwardDom backwardValue, ?_, ?_⟩
  · exact TensorDomainStructure.hom_ext fun _ => LinearMap.ext fun x => scalarUnit.symm_apply_apply x
  · exact TensorDomainStructure.hom_ext fun _ => LinearMap.ext fun x => scalarUnit.apply_symm_apply x

/-- 係数単位同型を各担体上の係数の作用で読む。 -/
theorem tensorUnitAt_onSort (A : Diagrams k T) (s : T.SortType) :
    ((tensorUnitAt A).hom.val s).hom = (scalarUnit (k := k) (M := A.carrier s)).toLinearMap := rfl

end Unit

variable [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  (M : K → ModuleCat.{u} k) (Γ : List K)
/-- 係数塔を入力の各位置で適用する。 -/
private def towerInputs :
    InputTensor S (extendCarriers R (extendCarriers k M R) S) Γ ≃ₗ[S]
      InputTensor S (extendCarriers k M S) Γ :=
  PiTensorProduct.congr fun i : TensorPosition Γ =>
    TensorRealization.scalarTower (k := k) (R := R) (S := S) (M := M i.1)

/-- 入力テンソルの係数変更と担体ごとの比較を純テンソルで比較する。 -/
private theorem towerInputs_change (z : S ⊗[R] (R ⊗[k] InputTensor k M Γ)) :
    towerInputs M Γ (inputTensorBaseChange R (extendCarriers k M R) S Γ
      ((inputTensorBaseChange k M R Γ).toLinearMap.baseChange S z)) =
      inputTensorBaseChange k M S Γ (TensorRealization.scalarTower z) := by
  let e := TensorRealization.scalarTower (k := k) (R := R) (S := S) (M := InputTensor k M Γ)
  let m := (towerInputs (R := R) (S := S) M Γ).toLinearMap.comp
    ((inputTensorBaseChange R (extendCarriers k M R) S Γ).toLinearMap.comp
      ((inputTensorBaseChange k M R Γ).toLinearMap.baseChange S))
  have hm : m.comp e.symm.toLinearMap = (inputTensorBaseChange k M S Γ).toLinearMap := by
    apply domainChangedInput_ext M Γ
    intro x
    have hy : e.symm ((1 : S) ⊗ₜ[k] PiTensorProduct.tprod k x) =
        (1 : S) ⊗ₜ[R] ((1 : R) ⊗ₜ[k] PiTensorProduct.tprod k x) := by
      apply e.injective
      rw [e.apply_symm_apply, scalarTower_tmul, one_smul]
    change m (e.symm _) = _
    rw [hy]
    simp only [m, LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
      inputTensorBaseChange_unit_tprod, towerInputs]
    let y (i : TensorPosition Γ) : extendCarriers k M R i.1 := (1 : R) ⊗ₜ[k] x i
    let u (i : TensorPosition Γ) : extendCarriers R (extendCarriers k M R) S i.1 := (1 : S) ⊗ₜ[R] y i
    refine (congrArg (towerInputs (R := R) (S := S) M Γ)
      (inputTensorBaseChange_unit_tprod R (extendCarriers k M R) S Γ y)).trans ?_
    refine (PiTensorProduct.congr_tprod
      (fun i : TensorPosition Γ => TensorRealization.scalarTower (k := k) (R := R) (S := S) (M := M i.1)) u).trans ?_
    exact congrArg (PiTensorProduct.tprod S) (funext fun i =>
      (scalarTower_tmul (k := k) (1 : S) (1 : R) (x i)).trans (congrArg (fun a : S => a ⊗ₜ[k] x i) (one_smul R (1 : S))))
  exact (congrArg m (e.symm_apply_apply z).symm).trans (DFunLike.congr_fun hm (e z))

variable {M Γ}
/-- 指定部分加群のテンソルの元を二つの経路で同じ入力に送る。 -/
private theorem towerDomain_point (D : Submodule k (InputTensor k M Γ)) (z : S ⊗[R] (R ⊗[k] D)) :
    towerInputs M Γ (extendDomainMap S (extendedDomain R D.subtype).subtype
      (((extendDomainMap R D.subtype).rangeRestrict.baseChange S) z)) =
      extendDomainMap S D.subtype (TensorRealization.scalarTower z) := by
  let q := (extendDomainMap R D.subtype).rangeRestrict
  have eql : (extendedDomain R D.subtype).subtype.comp q =
      (inputTensorBaseChange k M R Γ).toLinearMap.comp (D.subtype.baseChange R) := rfl
  have eqS := congrArg (fun a => LinearMap.baseChange S a) eql
  simp only [LinearMap.baseChange_comp] at eqS
  change towerInputs M Γ (inputTensorBaseChange R (extendCarriers k M R) S Γ
    (((extendedDomain R D.subtype).subtype.baseChange S) ((q.baseChange S) z))) =
    inputTensorBaseChange k M S Γ ((D.subtype.baseChange S) (TensorRealization.scalarTower z))
  rw [show ((extendedDomain R D.subtype).subtype.baseChange S) ((q.baseChange S) z) = _ from
    DFunLike.congr_fun eqS z, LinearMap.comp_apply, towerInputs_change M Γ]
  exact congrArg (inputTensorBaseChange k M S Γ) (DFunLike.congr_fun (scalarTower_natural D.subtype) z)

/-- 両方向の像への所属を、定義域のテンソルからの全射によって示す。 -/
private theorem towerDomain_mem (D : Submodule k (InputTensor k M Γ))
    (x : InputTensor S (extendCarriers R (extendCarriers k M R) S) Γ) :
    x ∈ extendedDomain S (extendedDomain R D.subtype).subtype ↔
      towerInputs M Γ x ∈ extendedDomain S D.subtype := by
  let q := (extendDomainMap R D.subtype).rangeRestrict
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨z, rfl⟩ := (show Function.Surjective (q.baseChange S) from
      LinearMap.lTensor_surjective S (LinearMap.surjective_rangeRestrict _)) w
    exact ⟨_, (towerDomain_point D z).symm⟩
  · rintro ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := (TensorRealization.scalarTower (k := k) (R := R) (S := S) (M := D)).surjective z
    exact ⟨q.baseChange S w, (towerInputs (R := R) (S := S) M Γ).injective ((towerDomain_point D w).trans hz)⟩

/-- 中間の像の包含をさらに係数変更したときの単射性は、合成した係数変更だけで判定できる。 -/
theorem tensor_image_injective (R : Type u) [CommRing R] [Algebra k R] [Algebra R S]
    [IsScalarTower k R S] (D : Submodule k (InputTensor k M Γ))
    (h : Function.Injective (D.subtype.baseChange S)) :
    Function.Injective ((extendedDomain R D.subtype).subtype.baseChange S) := by
  let q := (extendDomainMap R D.subtype).rangeRestrict
  have onto : Function.Surjective (q.baseChange S) :=
    LinearMap.lTensor_surjective S (LinearMap.surjective_rangeRestrict _)
  intro x y hxy
  obtain ⟨x, rfl⟩ := onto x
  obtain ⟨y, rfl⟩ := onto y
  apply congrArg (q.baseChange S)
  apply (scalarTower (k := k) (R := R) (S := S)).injective
  apply (show Function.Injective (extendDomainMap S D.subtype) from
    (inputTensorBaseChange k M S Γ).injective.comp h)
  rw [← towerDomain_point D x, ← towerDomain_point D y]
  exact congrArg (towerInputs (R := R) (S := S) M Γ)
    (congrArg (inputTensorBaseChange R (extendCarriers k M R) S Γ) hxy)

/-- 二つの係数変更での単射性から中間の図式をさらに変更する条件を導く。 -/
theorem tensor_tower_injective (A : Diagrams k T)
    (h : ∀ p, Function.Injective ((A.dom p).subtype.baseChange R))
    (g : ∀ p, Function.Injective ((A.dom p).subtype.baseChange S)) (p : T.Partial) :
    Function.Injective (((extendTensorAt R A h).dom p).subtype.baseChange S) :=
  tensor_image_injective R (A.dom p) (g p)

/-- 中間の像上の値を係数変更した結果と、直接変更した値の比較。 -/
private theorem tensor_tower_value {V : Type u} [AddCommGroup V] [Module k V]
    (D : Submodule k (InputTensor k M Γ)) (v : D →ₗ[k] V)
    (h : Function.Injective (D.subtype.baseChange R))
    (g : Function.Injective (D.subtype.baseChange S))
    (x : extendedDomain S (extendedDomain R D.subtype).subtype) (y : extendedDomain S D.subtype)
    (hy : towerInputs M Γ x.val = y.val) :
    scalarTower (tensorPartialAt S _ (tensorPartialAt R D v h) (tensor_image_injective R D g) x) =
      tensorPartialAt S D v g y := by
  let q := (extendDomainMap R D.subtype).rangeRestrict
  obtain ⟨w, hw⟩ := x.property
  obtain ⟨z, rfl⟩ := (show Function.Surjective (q.baseChange S) from
    LinearMap.lTensor_surjective S (LinearMap.surjective_rangeRestrict _)) w
  have eqy := (towerDomain_point D z).symm.trans ((congrArg (towerInputs (R := R) (S := S) M Γ) hw).trans hy)
  rw [tensorPartialAt_apply _ _ _ x _ hw, tensorPartialAt_apply D v g y _ eqy]
  have comp : (tensorPartialAt R D v h).comp q = v.baseChange R :=
    LinearMap.ext fun d => tensorPartialAt_apply D v h (q d) d rfl
  have eqS := congrArg (fun a => LinearMap.baseChange S a) comp
  simp only [LinearMap.baseChange_comp] at eqS
  exact (congrArg (scalarTower (k := k) (R := R) (S := S))
    (DFunLike.congr_fun eqS z)).trans (DFunLike.congr_fun (scalarTower_natural v) z)

/-- 定理14.2 の係数合成比較。中間と最終の係数での単射性から両方向の図式の射を構成する。 -/
def tensorTowerAt (A : Diagrams k T)
    (h : ∀ p, Function.Injective ((A.dom p).subtype.baseChange R))
    (g : ∀ p, Function.Injective ((A.dom p).subtype.baseChange S)) :
    (show Diagrams S T from extendTensorAt S (extendTensorAt R A h) (tensor_tower_injective A h g)) ≅
      (show Diagrams S T from extendTensorAt S A g) := by
  let e := structureScalarTower (R := R) (S := S) A.toTensorStructure
  let E : Diagrams S T := extendTensorAt S (extendTensorAt R A h) (tensor_tower_injective A h g)
  let N : Diagrams S T := extendTensorAt S A g
  have forwardRel (r : T.Rel) (x : E.rel r) := (towerDomain_mem (A.rel r) x.val).mp x.property
  have forwardDom (p : T.Partial) (x : E.dom p) := (towerDomain_mem (A.dom p) x.val).mp x.property
  have backward (Γ : List T.SortType) (D : Submodule k (InputTensor k A.carrier Γ))
      (x : extendedDomain S D.subtype) :
      (towerInputs (R := R) (S := S) A.carrier Γ).symm x.val ∈
        extendedDomain S (extendedDomain R D.subtype).subtype := by
    apply (towerDomain_mem D _).mpr
    rw [LinearEquiv.apply_symm_apply]
    exact x.property
  refine {
    hom := homOfLinearMaps e.hom forwardRel forwardDom
      (fun p x => tensor_tower_value (A.dom p) (A.partialValue p) (h p) (g p) x _ rfl)
    inv := homOfLinearMaps e.inv (fun r => backward _ (A.rel r)) (fun p => backward _ (A.dom p)) ?_
    hom_inv_id := TensorDomainStructure.hom_ext fun s =>
      congrArg (fun m => TensorStructure.Hom.onSort m s) e.hom_inv_id
    inv_hom_id := TensorDomainStructure.hom_ext fun s =>
      congrArg (fun m => TensorStructure.Hom.onSort m s) e.inv_hom_id }
  intro p x
  apply (scalarTower (k := k) (R := R) (S := S)).injective
  change scalarTower (scalarTower.symm (N.partialValue p x)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact (tensor_tower_value (A.dom p) (A.partialValue p) (h p) (g p) _ x
    ((towerInputs (R := R) (S := S) A.carrier _).apply_symm_apply x.val)).symm

/-- 係数合成比較の各担体での作用は純テンソルの二つの係数を掛ける写像である。 -/
theorem tensorTowerAt_onSort (A : Diagrams k T)
    (h : ∀ p, Function.Injective ((A.dom p).subtype.baseChange R))
    (g : ∀ p, Function.Injective ((A.dom p).subtype.baseChange S)) (s : T.SortType) :
    ((tensorTowerAt A h g).hom.val s).hom =
      (scalarTower (k := k) (R := R) (S := S) (M := A.carrier s)).toLinearMap := rfl

end SHIGURE.Transport
