import Formal.SHIGURE.Part3.SemanticChanges.TensorTheorySemantics

/-! # Specified domains under typed tensor theory changes

## Implementation notes

The relation and partial-domain declarations of Construction 4.8 are retained
verbatim, separately from ordinary interpretation semantics.
-/

open CategoryTheory Opposite
open scoped TensorProduct
universe u v w
noncomputable section
namespace SHIGURE.SemanticChanges
open CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

namespace TensorTheory
open TensorRealization
variable {k R : Type u} [CommRing k] [CommRing R] {S T W : Signature.{u}}

/-- Construction 4.8 with separately specified relation and partial-domain
modules. Total operations and quantities still accept full typed programs.
The specified domain inclusions and value maps are transported along their typed slots. -/
structure SpecifiedDomainSubstitution (k : Type u) (S T : Signature.{u}) extends Substitution k S T where
  relation : S.Rel → T.Rel
  partialOp : S.Partial → T.Partial
  relationInputs : ∀ r, (S.relInputs r).map onSort = T.relInputs (relation r)
  partialInputs : ∀ p, (S.partialArity p).inputs.map onSort = (T.partialArity (partialOp p)).inputs
  partialOutput : ∀ p, onSort (S.partialArity p).output = (T.partialArity (partialOp p)).output

/-- The actual linear isomorphism of the renamed input tensor with the specified input module. -/
def domainInputs (A : TensorStructure R T) (f : S.SortType → T.SortType)
    (Γ : List S.SortType) (Δ : List T.SortType) (h : Γ.map f = Δ) :
    InputTensor R (A.carrier ∘ f) Γ ≃ₗ[R] InputTensor R A.carrier Δ := by
  subst Δ
  exact renamedArgumentsEquiv (S := S) A f Γ

/-- Pullback of an actual model with specified submodules, including the whole partial value map. -/
def domainStructure (i : SpecifiedDomainSubstitution R S T) (A : TensorDomainStructure R T) :
    TensorDomainStructure R S where
  toTensorStructure := structurePullback i.toSubstitution A.toTensorStructure
  rel r := (A.rel (i.relation r)).comap
    (domainInputs A.toTensorStructure i.onSort _ _ (i.relationInputs r)).toLinearMap
  dom p := (A.dom (i.partialOp p)).comap
    (domainInputs A.toTensorStructure i.onSort _ _ (i.partialInputs p)).toLinearMap
  partialValue p :=
    let d := (domainInputs A.toTensorStructure i.onSort _ _ (i.partialInputs p)).toLinearMap
    let D := A.dom (i.partialOp p)
    let factor := (d.comp (D.comap d).subtype).codRestrict D (fun x => x.property)
    ((eqToIso (congrArg A.carrier (i.partialOutput p).symm)).hom.hom).comp
      ((A.partialValue (i.partialOp p)).comp factor)

/-- Commute a structure morphism with transport between equal sort indices.
This aligns output casts when restricting specified partial values and their preserving morphisms. -/
private theorem domainCarrier_naturality {A B : TensorStructure R T}
    (g : A ⟶ B) {s t : T.SortType} (e : s = t) (x : A.carrier s) :
    (eqToIso (congrArg B.carrier e)).hom (g.onSort s x) =
      g.onSort t ((eqToIso (congrArg A.carrier e)).hom x) := by
  cases e
  rfl

/-- Commute ordered-input reindexing with the tensor map induced by a structure
morphism. This transfers preservation of relation and partial-domain membership to a specified-domain reduct. -/
private theorem domainInputs_map {A B : TensorStructure R T} (i : Substitution R S T)
    (g : A ⟶ B) (Γ : List S.SortType) (Δ : List T.SortType) (e : Γ.map i.onSort = Δ)
    (z : InputTensor R (A.carrier ∘ i.onSort) Γ) :
    domainInputs B i.onSort Γ Δ e (TensorDomainStructure.inputMap ((pullback i).map g) Γ z) =
      TensorDomainStructure.inputMap g Δ (domainInputs A i.onSort Γ Δ e z) := by
  subst Δ
  have maps : (renamedArgumentsEquiv (S := S) B i.onSort Γ).toLinearMap.comp
      (TensorDomainStructure.inputMap ((pullback i).map g) Γ) =
      (TensorDomainStructure.inputMap g (Γ.map i.onSort)).comp
        (renamedArgumentsEquiv (S := S) A i.onSort Γ).toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change renamedArgumentsEquiv B i.onSort Γ
        (PiTensorProduct.map (fun j : TensorPosition Γ => g.onSort (i.onSort j.1))
          (PiTensorProduct.tprod R x)) =
      PiTensorProduct.map (fun j : TensorPosition (Γ.map i.onSort) => g.onSort j.1)
        (renamedArgumentsEquiv A i.onSort Γ (PiTensorProduct.tprod R x))
    simp only [PiTensorProduct.map_tprod, renamedArgumentsEquiv_tprod]
    apply congrArg (PiTensorProduct.tprod R)
    funext j
    obtain ⟨l, rfl⟩ := (TensorPosition.mapEquiv i.onSort Γ).surjective j
    rw [renameArguments_apply_mapEquiv, renameArguments_apply_mapEquiv]
    exact domainCarrier_naturality g (congrArg Sigma.fst (TensorPosition.mapEquiv_apply i.onSort Γ l)).symm (x l)
  exact DFunLike.congr_fun maps z

/-- Restrict a specified-domain diagram morphism along its typed substitution.
Input naturality transfers membership preservation, and output transport preserves the entire partial value map. -/
private def domainMap (i : SpecifiedDomainSubstitution R S T) {A B : TensorDomainStructure.Diagrams R T}
    (h : A ⟶ B) : (show TensorDomainStructure.Diagrams R S from domainStructure i A) ⟶
      (show TensorDomainStructure.Diagrams R S from domainStructure i B) := by
  let g := TensorDomainStructure.forgetHom h
  let gi := (pullback i.toSubstitution).map g
  let a := TensorDomainStructure.readLinearArrow h
  have rel r (x : (domainStructure i A).rel r) :
      TensorDomainStructure.inputMap gi (S.relInputs r) x.val ∈ (domainStructure i B).rel r := by
    change domainInputs B.toTensorStructure i.onSort _ _ (i.relationInputs r)
      (TensorDomainStructure.inputMap gi _ x.val) ∈ B.rel (i.relation r)
    rw [domainInputs_map i.toSubstitution g]
    exact a.relation (i.relation r) ⟨_, x.property⟩
  have dom p (x : (domainStructure i A).dom p) :
      TensorDomainStructure.inputMap gi (S.partialArity p).inputs x.val ∈ (domainStructure i B).dom p := by
    change domainInputs B.toTensorStructure i.onSort _ _ (i.partialInputs p)
      (TensorDomainStructure.inputMap gi _ x.val) ∈ B.dom (i.partialOp p)
    rw [domainInputs_map i.toSubstitution g]
    exact a.domain (i.partialOp p) ⟨_, x.property⟩
  refine TensorDomainStructure.homOfLinearMaps gi rel dom ?_
  intro p x
  let x' : A.dom (i.partialOp p) := ⟨domainInputs A.toTensorStructure i.onSort _ _ (i.partialInputs p) x.val, x.property⟩
  let y' : B.dom (i.partialOp p) := ⟨domainInputs B.toTensorStructure i.onSort _ _ (i.partialInputs p)
    (TensorDomainStructure.inputMap gi _ x.val), dom p x⟩
  change g.onSort _ ((eqToIso (congrArg A.carrier (i.partialOutput p).symm)).hom (A.partialValue _ x')) =
    (eqToIso (congrArg B.carrier (i.partialOutput p).symm)).hom (B.partialValue _ y')
  refine (domainCarrier_naturality g (i.partialOutput p).symm (A.partialValue _ x')).symm.trans ?_
  apply congrArg (fun v => (eqToIso (congrArg B.carrier (i.partialOutput p).symm)).hom v)
  refine (a.value (i.partialOp p) x').trans (congrArg (B.partialValue _) (Subtype.ext ?_))
  exact (domainInputs_map i.toSubstitution g _ _ (i.partialInputs p) x.val).symm

/-- Every domain-preserving linear family restricts; no reflection of membership is assumed. -/
def domainPullback (i : SpecifiedDomainSubstitution R S T) :
    TensorDomainStructure.Diagrams R T ⥤ TensorDomainStructure.Diagrams R S where
  obj := domainStructure i
  map h := domainMap i h
  map_id _ := TensorDomainStructure.hom_ext fun _ => rfl
  map_comp _ _ := TensorDomainStructure.hom_ext fun _ => rfl

/-- Relate a submodule inclusion to the inclusion of its inverse image under a
linear equivalence. This square is the source of the scalar-extension comparison for renamed domains. -/
private theorem domainSubtype_square {X Y : Type u} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (e : X ≃ₗ[k] Y) (D : Submodule k Y) :
    D.subtype.comp (e.ofSubmodule' D).toLinearMap =
      e.toLinearMap.comp (D.comap e.toLinearMap).subtype := by
  exact LinearMap.ext fun _ => rfl

/-- Extend the inverse-image inclusion square to coefficients and evaluate it on
a domain tensor. This compares the two domain presentations before proving equality of their images. -/
private theorem domainSubtype_change [Algebra k R] {X Y : Type u} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (e : X ≃ₗ[k] Y) (D : Submodule k Y)
    (z : R ⊗[k] (D.comap e.toLinearMap)) :
    D.subtype.baseChange R ((e.ofSubmodule' D).baseChange k R _ _ z) =
      e.toLinearMap.baseChange R ((D.comap e.toLinearMap).subtype.baseChange R z) := by
  have b := congrArg (fun m : D.comap e.toLinearMap →ₗ[k] Y => m.baseChange R) (domainSubtype_square e D)
  simp only [LinearMap.baseChange_comp] at b
  exact DFunLike.congr_fun b z

/-- Transfer universal injectivity of a domain inclusion along a linear equivalence.
This is the admissibility step that permits scalar extension after specified-domain restriction. -/
private theorem domainComap_admits {X Y : Type u} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (e : X ≃ₗ[k] Y) (D : Submodule k Y)
    (h : UniversallyInjective D.subtype) : UniversallyInjective (D.comap e.toLinearMap).subtype := by
  intro R _ _ x y hxy
  apply ((e.ofSubmodule' D).baseChange k R _ _).injective
  apply h R
  rw [domainSubtype_change, domainSubtype_change, hxy]

/-- Pullback of a specified-domain structure preserves admissibility for scalar extension. -/
theorem domain_admits_baseChange (i : SpecifiedDomainSubstitution k S T) (A : TensorDomainStructure k T)
    (hA : A.AdmitsBaseChange) : (domainStructure i A).AdmitsBaseChange := by
  intro p
  exact domainComap_admits (domainInputs A.toTensorStructure i.onSort _ _ (i.partialInputs p))
    (A.dom (i.partialOp p)) (hA (i.partialOp p))

/-- Apply a coefficient map to the replacement programs while retaining the
relation and partial-operation names and their typing equalities. This syntactic
construction does not require an admissibility hypothesis on a model. -/
def SpecifiedDomainSubstitution.mapScalars (i : SpecifiedDomainSubstitution k S T) (b : k →+* R) :
    SpecifiedDomainSubstitution R S T where
  toSubstitution := i.toSubstitution.mapScalars b
  relation := i.relation
  partialOp := i.partialOp
  relationInputs := i.relationInputs
  partialInputs := i.partialInputs
  partialOutput := i.partialOutput

/-- Commute sort-equality transport with a unit pure tensor in scalar extension.
This is the carrier calculation used to match renamed input positions after base change. -/
private theorem domainCarrier_unit [Algebra k R] (A : TensorStructure k T)
    {s t : T.SortType} (e : s = t) (x : A.carrier s) :
    (eqToIso (congrArg (extendStructure k R A).carrier e)).hom
        ((1 : R) ⊗ₜ[k] x) = (1 : R) ⊗ₜ[k] (eqToIso (congrArg A.carrier e)).hom x := by
  cases e
  rfl

/-- Scalar-extended maps out of an input tensor agree if they agree on all pure input tuples. -/
theorem domainChangedInput_ext [Algebra k R] {K : Type u} (M : K → ModuleCat.{u} k)
    (Γ : List K) {Y : Type u} [AddCommGroup Y] [Module R Y]
    {a b : R ⊗[k] InputTensor k M Γ →ₗ[R] Y}
    (h : ∀ x : (j : TensorPosition Γ) → M j.1,
      a ((1 : R) ⊗ₜ[k] PiTensorProduct.tprod k x) = b ((1 : R) ⊗ₜ[k] PiTensorProduct.tprod k x)) :
    a = b := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul r y =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      rw [← TensorProduct.smul_tmul (R := k) (R' := k) c r (PiTensorProduct.tprod k x)]
      have hr : (c • r) ⊗ₜ[k] PiTensorProduct.tprod k x =
          (c • r) • ((1 : R) ⊗ₜ[k] PiTensorProduct.tprod k x) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hr, map_smul, map_smul, h x]
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]

/-- Commute the ordered-input reindexing equivalence with input-tensor base change.
The pure-tuple calculation retains every argument occurrence even when the sort map merges sorts. -/
private theorem domainInputs_baseChange [Algebra k R] (A : TensorStructure k T) (f : S.SortType → T.SortType)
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
  let u (j : TensorPosition Γ) : (extendStructure k R A).carrier (f j.1) := (1 : R) ⊗ₜ[k] x j
  change renamedArgumentsEquiv (extendStructure k R A) f Γ (PiTensorProduct.tprod R u) = _
  rw [renamedArgumentsEquiv_tprod (S := S) (extendStructure k R A) f Γ u]
  apply congrArg (PiTensorProduct.tprod R)
  funext j
  obtain ⟨l, rfl⟩ := (TensorPosition.mapEquiv f Γ).surjective j
  rw [renameArguments_apply_mapEquiv, renameArguments_apply_mapEquiv]
  exact domainCarrier_unit (R := R) A (congrArg Sigma.fst (TensorPosition.mapEquiv_apply f Γ l)).symm (x l)

/-- Match scalar-extended points of a pulled-back domain with points of the
original extended domain under input reindexing. This supplies the witnesses for comparing their image submodules. -/
private theorem domainChangedPoint [Algebra k R] (A : TensorStructure k T) (f : S.SortType → T.SortType)
    (Γ : List S.SortType) (Δ : List T.SortType) (e : Γ.map f = Δ)
    (D : Submodule k (InputTensor k A.carrier Δ)) (z : R ⊗[k] D.comap (domainInputs A f Γ Δ e).toLinearMap) :
    domainInputs (extendStructure k R A) f Γ Δ e
        (extendDomainMap (M := A.carrier ∘ f) R (D.comap (domainInputs A f Γ Δ e).toLinearMap).subtype z) =
      extendDomainMap R D.subtype (((domainInputs A f Γ Δ e).ofSubmodule' D).baseChange k R _ _ z) := by
  let d := domainInputs A f Γ Δ e
  have h := DFunLike.congr_fun (domainInputs_baseChange (R := R) A f Γ Δ e)
    ((D.comap d.toLinearMap).subtype.baseChange R z)
  exact h.trans (congrArg (inputTensorBaseChange k A.carrier R Δ) (domainSubtype_change d D z).symm)

/-- Identify scalar extension of a pulled-back domain with the inverse image of
the original extended domain. The base-changed submodule equivalence compares both image-membership directions. -/
private theorem domainChangedRange [Algebra k R] (A : TensorStructure k T) (f : S.SortType → T.SortType)
    (Γ : List S.SortType) (Δ : List T.SortType) (e : Γ.map f = Δ) (D : Submodule k (InputTensor k A.carrier Δ)) :
    extendedDomain (M := A.carrier ∘ f) R (D.comap (domainInputs A f Γ Δ e).toLinearMap).subtype =
      (extendedDomain R D.subtype).comap (domainInputs (extendStructure k R A) f Γ Δ e).toLinearMap := by
  let d := domainInputs A f Γ Δ e
  let dR := domainInputs (extendStructure k R A) f Γ Δ e
  let q := (d.ofSubmodule' D).baseChange k R _ _
  apply Submodule.ext
  intro x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨q z, (domainChangedPoint A f Γ Δ e D z).symm⟩
  · rintro ⟨w, hw⟩
    obtain ⟨z, rfl⟩ := q.surjective w
    exact ⟨z, dR.injective ((domainChangedPoint A f Γ Δ e D z).trans hw)⟩

/-- Compute an extended partial value using a chosen tensor representative of its
domain point. Universal injectivity of the domain inclusion ensures that the extended value is well defined. -/
private theorem domainPartial_at [Algebra k R] {K : Type u} {M : K → ModuleCat.{u} k}
    {Γ : List K} {V : Type u} [AddCommGroup V] [Module k V]
    (D : Submodule k (InputTensor k M Γ)) (v : D →ₗ[k] V) (h : UniversallyInjective D.subtype)
    (x : extendedDomain R D.subtype) (z : R ⊗[k] D) (hz : extendDomainMap R D.subtype z = x.val) :
    extendTypedPartial R D.subtype v h x = v.baseChange R z :=
  (congrArg (extendTypedPartial R D.subtype v h) (Subtype.ext hz.symm)).trans
    (extendTypedPartial_apply _ _ _ z)

/-- Commute scalar extension of an entire partial value map with input and output
reindexing. Universal injectivity supplies well-defined extension, while equal underlying points align the domains. -/
private theorem domainPartial_change [Algebra k R] (A : TensorStructure k T) (f : S.SortType → T.SortType)
    (Γ : List S.SortType) (Δ : List T.SortType) (e : Γ.map f = Δ)
    (D : Submodule k (InputTensor k A.carrier Δ)) (hD : UniversallyInjective D.subtype)
    {s t : T.SortType} (out : s = t) (v : D →ₗ[k] A.carrier t)
    (x : extendedDomain (M := A.carrier ∘ f) R (D.comap (domainInputs A f Γ Δ e).toLinearMap).subtype)
    (y : (extendedDomain R D.subtype).comap (domainInputs (extendStructure k R A) f Γ Δ e).toLinearMap)
    (hxy : x.val = y.val) :
    extendTypedPartial R (D.comap (domainInputs A f Γ Δ e).toLinearMap).subtype
        (((eqToIso (congrArg A.carrier out.symm)).hom.hom).comp
          (v.comp ((domainInputs A f Γ Δ e).ofSubmodule' D).toLinearMap))
        (domainComap_admits _ D hD) x =
      (eqToIso (congrArg (extendStructure k R A).carrier out.symm)).hom
        (extendTypedPartial R D.subtype v hD
          ((domainInputs (extendStructure k R A) f Γ Δ e).ofSubmodule' _ y)) := by
  subst t
  let d := domainInputs A f Γ Δ e
  let dR := domainInputs (extendStructure k R A) f Γ Δ e
  let q := d.ofSubmodule' D
  let P := D.comap d.toLinearMap
  obtain ⟨z, hz⟩ := x.property
  let w := q.baseChange k R _ _ z
  have hy : extendDomainMap R D.subtype w = (dR.ofSubmodule' _ y).val :=
    (domainChangedPoint A f Γ Δ e D z).symm.trans (congrArg dR (hz.trans hxy))
  change extendTypedPartial R P.subtype (v.comp q.toLinearMap) _ x =
    extendTypedPartial R D.subtype v hD (dR.ofSubmodule' _ y)
  rw [domainPartial_at P _ _ x z hz, domainPartial_at D v hD _ w hy]
  exact DFunLike.congr_fun (LinearMap.baseChange_comp (A := R) q.toLinearMap v) z

/-- A tensor domain structure is determined by its tensor structure, relations, domains, and partial values. -/
theorem domainData_ext {A B : TensorDomainStructure R S} (h : A.toTensorStructure = B.toTensorStructure)
    (hr : HEq A.rel B.rel) (hd : HEq A.dom B.dom) (hv : HEq A.partialValue B.partialValue) : A = B := by
  rcases A with ⟨A, ar, ad, av⟩
  rcases B with ⟨B, br, bd, bv⟩
  change A = B at h
  subst B
  have hr' : ar = br := eq_of_heq hr
  subst br
  have hd' : ad = bd := eq_of_heq hd
  subst bd
  have hv' : av = bv := eq_of_heq hv
  subst bv
  rfl

/-- Partial linear maps on equal domains agree if their values agree on equal underlying inputs. -/
theorem domainValues_heq {J : Type u} {X Y : J → Type u}
    [∀ j, AddCommGroup (X j)] [∀ j, Module R (X j)] [∀ j, AddCommGroup (Y j)] [∀ j, Module R (Y j)]
    {D E : (j : J) → Submodule R (X j)} {v : (j : J) → D j →ₗ[R] Y j}
    {w : (j : J) → E j →ₗ[R] Y j} (hD : D = E)
    (h : ∀ j (x : D j) (y : E j), x.val = y.val → v j x = w j y) : HEq v w := by
  subst E
  exact heq_of_eq (funext fun j => LinearMap.ext fun x => h j x x rfl)

/-- Extending scalars commutes with pullback of relations, specified domains, and partial values. -/
theorem domain_coefficient_square [Algebra k R] (i : SpecifiedDomainSubstitution k S T)
    (A : TensorDomainStructure k T) (hA : A.AdmitsBaseChange) :
    TensorDomainStructure.extend R (domainStructure i A) (domain_admits_baseChange i A hA) =
      domainStructure (i.mapScalars (algebraMap k R)) (TensorDomainStructure.extend R A hA) := by
  let L := TensorDomainStructure.extend R (domainStructure i A) (domain_admits_baseChange i A hA)
  let N := domainStructure (i.mapScalars (algebraMap k R)) (TensorDomainStructure.extend R A hA)
  have hr : L.rel = N.rel := funext fun r =>
    domainChangedRange (R := R) A.toTensorStructure i.onSort _ _ (i.relationInputs r) (A.rel _)
  have hd : L.dom = N.dom := funext fun p =>
    domainChangedRange (R := R) A.toTensorStructure i.onSort _ _ (i.partialInputs p) (A.dom _)
  refine domainData_ext (A := L) (B := N) (Functor.congr_obj (coefficient_square (R := R) i.toSubstitution) A.toTensorStructure)
    (heq_of_eq hr) (heq_of_eq hd) ?_
  apply domainValues_heq (X := fun p : S.Partial => InputTensor R L.carrier (S.partialArity p).inputs)
    (Y := fun p : S.Partial => (L.carrier (S.partialArity p).output : Type u)) (v := L.partialValue)
    (w := N.partialValue) hd
  intro p x y hxy
  exact domainPartial_change A.toTensorStructure i.onSort _ _ (i.partialInputs p) (A.dom (i.partialOp p))
    (hA _) (i.partialOutput p) (A.partialValue _) x y hxy

end TensorTheory
end SHIGURE.SemanticChanges
