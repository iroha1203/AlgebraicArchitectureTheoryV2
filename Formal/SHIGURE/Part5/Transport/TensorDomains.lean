import Formal.SHIGURE.Part3.SemanticChanges.CoefficientDomainTheorySemantics

/-!
# 定理14.2　指定した係数変更に沿うテンソル定義域

## Implementation notes

第4章の `TensorDomainStructure.extend` は全係数代数上で部分操作を実現する。
ここでは一つの係数変更の下での単射性を使い、同じ入力テンソルの中の像に
値を降ろす。部分操作を純テンソル上だけで比較すると、線形結合上の値が
失われるため、入力の並べ替えを定義域全体のテンソルに適用する。
関係の像とその逆像の比較には単射性を要しない。包含自体の単射性は別に扱う。
-/

open CategoryTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport
open TensorRealization SemanticChanges.TensorTheory

variable {k R K : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {S T : Signature.{u}} {M : K → ModuleCat.{u} k} {Γ : List K}
  {V : Type u} [AddCommGroup V] [Module k V]

/-- 定理14.2 の指定包含の単射性を使い、変更後の像の各点に一意な代表を取る。 -/
def tensorPartialAt (R : Type u) [CommRing R] [Algebra k R]
    (D : Submodule k (InputTensor k M Γ)) (v : D →ₗ[k] V)
    (h : Function.Injective (D.subtype.baseChange R)) :
    extendedDomain R D.subtype →ₗ[R] R ⊗[k] V :=
  (v.baseChange R).comp (LinearEquiv.ofInjective (extendDomainMap R D.subtype)
    ((inputTensorBaseChange k M R Γ).injective.comp h)).symm.toLinearMap

/-- `tensorPartialAt` の計算則。定義域テンソルの任意の代表を使える。 -/
theorem tensorPartialAt_apply (D : Submodule k (InputTensor k M Γ)) (v : D →ₗ[k] V)
    (h : Function.Injective (D.subtype.baseChange R))
    (x : extendedDomain R D.subtype) (z : R ⊗[k] D) (hz : extendDomainMap R D.subtype z = x.val) :
    tensorPartialAt R D v h x = v.baseChange R z := by
  let e := LinearEquiv.ofInjective (extendDomainMap R D.subtype)
    ((inputTensorBaseChange k M R Γ).injective.comp h)
  have he : e z = x := Subtype.ext hz
  exact congrArg (v.baseChange R) ((congrArg e.symm he.symm).trans (e.symm_apply_apply z))

/-- 定理14.2 の一つの環射について、構成4.8 の指定部分加群と部分操作を実現する。 -/
def extendTensorAt (R : Type u) [CommRing R] [Algebra k R] (A : TensorDomainStructure k T)
    (hA : ∀ p, Function.Injective ((A.dom p).subtype.baseChange R)) :
    TensorDomainStructure R T where
  toTensorStructure := extendStructure k R A.toTensorStructure
  rel r := extendedDomain R (A.rel r).subtype
  dom p := extendedDomain R (A.dom p).subtype
  partialValue p := tensorPartialAt R (A.dom p) (A.partialValue p) (hA p)

/-- 部分加群の逆像の包含をテンソルした射の計算則。単射性と像の比較に共通に使う。 -/
private theorem tensor_subtype_change {X Y : Type u} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (e : X ≃ₗ[k] Y) (D : Submodule k Y)
    (z : R ⊗[k] (D.comap e.toLinearMap)) :
    D.subtype.baseChange R ((e.ofSubmodule' D).baseChange k R _ _ z) =
      e.toLinearMap.baseChange R ((D.comap e.toLinearMap).subtype.baseChange R z) := by
  have sq : D.subtype.comp (e.ofSubmodule' D).toLinearMap =
      e.toLinearMap.comp (D.comap e.toLinearMap).subtype := LinearMap.ext fun _ => rfl
  have h := congrArg (fun m : D.comap e.toLinearMap →ₗ[k] Y => m.baseChange R) sq
  simp only [LinearMap.baseChange_comp] at h
  exact DFunLike.congr_fun h z

/-- 定理14.2。指定した係数変更での単射性は入力の線形同型による逆像に移る。 -/
theorem tensor_comap_injective {X Y : Type u} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (e : X ≃ₗ[k] Y) (D : Submodule k Y)
    (h : Function.Injective (D.subtype.baseChange R)) :
    Function.Injective ((D.comap e.toLinearMap).subtype.baseChange R) := by
  intro x y hxy
  apply ((e.ofSubmodule' D).baseChange k R _ _).injective
  apply h
  rw [tensor_subtype_change, tensor_subtype_change, hxy]

/-- `extendTensorAt` を解釈の後にも適用できる。指定された部分操作だけを参照する。 -/
theorem tensor_named_injective (i : SpecifiedDomainSubstitution k S T)
    (A : TensorDomainStructure k T)
    (hA : ∀ p, Function.Injective ((A.dom p).subtype.baseChange R)) (p : S.Partial) :
    Function.Injective (((domainStructure i A).dom p).subtype.baseChange R) :=
  tensor_comap_injective (domainInputs A.toTensorStructure i.onSort _ _ (i.partialInputs p))
    (A.dom (i.partialOp p)) (hA _)

/-- 名前対応での入力比較を純テンソルから構成する。同じ sort の複数の出現も位置で区別する。 -/
private theorem tensor_inputs_change (A : TensorStructure k T) (f : S.SortType → T.SortType)
    (Γ : List S.SortType) (Δ : List T.SortType) (e : Γ.map f = Δ) :
    (domainInputs (extendStructure k R A) f Γ Δ e).toLinearMap.comp
      (inputTensorBaseChange k (A.carrier ∘ f) R Γ).toLinearMap =
    (inputTensorBaseChange k A.carrier R Δ).toLinearMap.comp
      ((domainInputs A f Γ Δ e).toLinearMap.baseChange R) := by
  subst Δ
  apply domainChangedInput_ext (A.carrier ∘ f) Γ
  intro x
  change renamedArgumentsEquiv (extendStructure k R A) f Γ
      (inputTensorBaseChange k (A.carrier ∘ f) R Γ ((1 : R) ⊗ₜ[k] PiTensorProduct.tprod k x)) =
    inputTensorBaseChange k A.carrier R (Γ.map f)
      ((renamedArgumentsEquiv A f Γ).toLinearMap.baseChange R ((1 : R) ⊗ₜ[k] PiTensorProduct.tprod k x))
  simp only [LinearMap.baseChange_tmul, LinearEquiv.coe_coe, inputTensorBaseChange_unit_tprod,
    renamedArgumentsEquiv_tprod]
  let y (j : TensorPosition Γ) : (extendStructure k R A).carrier (f j.1) := (1 : R) ⊗ₜ[k] x j
  change renamedArgumentsEquiv (extendStructure k R A) f Γ (PiTensorProduct.tprod R y) = _
  rw [renamedArgumentsEquiv_tprod (S := S) (extendStructure k R A) f Γ y]
  apply congrArg (PiTensorProduct.tprod R)
  funext j
  obtain ⟨l, rfl⟩ := (TensorPosition.mapEquiv f Γ).surjective j
  rw [TensorPosition.mapEquiv_apply, renameArguments_mapSorts, renameArguments_mapSorts]

/-- 定理14.2 の名前対応で、指定部分加群上の代表を両経路で同じ入力へ送る。 -/
theorem tensor_named_point (A : TensorStructure k T) (f : S.SortType → T.SortType)
    (Γ : List S.SortType) (Δ : List T.SortType) (e : Γ.map f = Δ)
    (D : Submodule k (InputTensor k A.carrier Δ))
    (z : R ⊗[k] D.comap (domainInputs A f Γ Δ e).toLinearMap) :
    domainInputs (extendStructure k R A) f Γ Δ e
        (extendDomainMap (M := A.carrier ∘ f) R (D.comap (domainInputs A f Γ Δ e).toLinearMap).subtype z) =
      extendDomainMap R D.subtype (((domainInputs A f Γ Δ e).ofSubmodule' D).baseChange k R _ _ z) := by
  let d := domainInputs A f Γ Δ e
  have h := DFunLike.congr_fun (tensor_inputs_change (R := R) A f Γ Δ e)
    ((D.comap d.toLinearMap).subtype.baseChange R z)
  exact h.trans (congrArg (inputTensorBaseChange k A.carrier R Δ) (tensor_subtype_change d D z).symm)

/-- 定理14.2。指定した関係と定義域のそれぞれについて、同じ入力で所属を保存し反映する。 -/
theorem tensor_named_mem_iff (A : TensorStructure k T) (f : S.SortType → T.SortType)
    (Γ : List S.SortType) (Δ : List T.SortType) (e : Γ.map f = Δ)
    (D : Submodule k (InputTensor k A.carrier Δ))
    (x : InputTensor R (extendCarriers k (A.carrier ∘ f) R) Γ) :
    x ∈ extendedDomain (M := A.carrier ∘ f) R (D.comap (domainInputs A f Γ Δ e).toLinearMap).subtype ↔
      domainInputs (extendStructure k R A) f Γ Δ e x ∈ extendedDomain R D.subtype := by
  let q := ((domainInputs A f Γ Δ e).ofSubmodule' D).baseChange k R _ _
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨q z, (tensor_named_point A f Γ Δ e D z).symm⟩
  · rintro ⟨w, hw⟩
    obtain ⟨z, rfl⟩ := q.surjective w
    exact ⟨z, (domainInputs (extendStructure k R A) f Γ Δ e).injective
      ((tensor_named_point A f Γ Δ e D z).trans hw)⟩

/-- 定理14.2。出力 sort の同定を通して、同一入力を持つ両経路の部分操作の値を比較する。 -/
theorem tensor_named_value (A : TensorStructure k T) (f : S.SortType → T.SortType)
    (Γ : List S.SortType) (Δ : List T.SortType) (e : Γ.map f = Δ)
    (D : Submodule k (InputTensor k A.carrier Δ)) (hD : Function.Injective (D.subtype.baseChange R))
    {s t : T.SortType} (out : s = t) (v : D →ₗ[k] A.carrier t)
    (x : extendedDomain (M := A.carrier ∘ f) R (D.comap (domainInputs A f Γ Δ e).toLinearMap).subtype)
    (y : (extendedDomain R D.subtype).comap (domainInputs (extendStructure k R A) f Γ Δ e).toLinearMap)
    (hxy : x.val = y.val) :
    tensorPartialAt R (D.comap (domainInputs A f Γ Δ e).toLinearMap)
        (((eqToIso (congrArg A.carrier out.symm)).hom.hom).comp
          (v.comp ((domainInputs A f Γ Δ e).ofSubmodule' D).toLinearMap))
        (tensor_comap_injective _ D hD) x =
      (eqToIso (congrArg (extendStructure k R A).carrier out.symm)).hom
        (tensorPartialAt R D v hD
          ((domainInputs (extendStructure k R A) f Γ Δ e).ofSubmodule' _ y)) := by
  subst t
  let d := domainInputs A f Γ Δ e
  let dR := domainInputs (extendStructure k R A) f Γ Δ e
  let q := d.ofSubmodule' D
  let P := D.comap d.toLinearMap
  obtain ⟨z, hz⟩ := x.property
  let w := q.baseChange k R _ _ z
  have hy : extendDomainMap R D.subtype w = (dR.ofSubmodule' _ y).val :=
    (tensor_named_point A f Γ Δ e D z).symm.trans (congrArg dR (hz.trans hxy))
  change tensorPartialAt R P (v.comp q.toLinearMap) _ x =
    tensorPartialAt R D v hD (dR.ofSubmodule' _ y)
  rw [tensorPartialAt_apply P _ _ x z hz, tensorPartialAt_apply D v hD _ w hy]
  exact DFunLike.congr_fun (LinearMap.baseChange_comp (A := R) q.toLinearMap v) z

/-- 定理14.2 の名前対応。指定係数での単射性から、全域操作・量・関係・部分操作を備えた
二つの構造の等式を得る。関係は像として比較するため単射性を必要としない。 -/
theorem tensor_named_square (i : SpecifiedDomainSubstitution k S T) (A : TensorDomainStructure k T)
    (hA : ∀ p, Function.Injective ((A.dom p).subtype.baseChange R)) :
    extendTensorAt R (domainStructure i A) (tensor_named_injective i A hA) =
      domainStructure (i.mapScalars (algebraMap k R)) (extendTensorAt R A hA) := by
  let L := extendTensorAt R (domainStructure i A) (tensor_named_injective i A hA)
  let N := domainStructure (i.mapScalars (algebraMap k R)) (extendTensorAt R A hA)
  have hr : L.rel = N.rel := funext fun r => Submodule.ext fun x =>
    tensor_named_mem_iff (R := R) A.toTensorStructure i.onSort _ _ (i.relationInputs r) (A.rel _) x
  have hd : L.dom = N.dom := funext fun p => Submodule.ext fun x =>
    tensor_named_mem_iff (R := R) A.toTensorStructure i.onSort _ _ (i.partialInputs p) (A.dom _) x
  refine domainData_ext (A := L) (B := N)
    (Functor.congr_obj (coefficient_square (R := R) i.toSubstitution) A.toTensorStructure)
    (heq_of_eq hr) (heq_of_eq hd) ?_
  apply domainValues_heq (X := fun p : S.Partial => InputTensor R L.carrier (S.partialArity p).inputs)
    (Y := fun p : S.Partial => (L.carrier (S.partialArity p).output : Type u)) (v := L.partialValue)
    (w := N.partialValue) hd
  intro p x y hxy
  exact tensor_named_value A.toTensorStructure i.onSort _ _ (i.partialInputs p) (A.dom (i.partialOp p))
    (hA _) (i.partialOutput p) (A.partialValue _) x y hxy

end SHIGURE.Transport
