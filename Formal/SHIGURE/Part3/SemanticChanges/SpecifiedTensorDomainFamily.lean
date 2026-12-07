import Formal.SHIGURE.Part3.SemanticChanges.CoefficientTheorySemantics
import Formal.SHIGURE.Part2.Tensor.DomainUnit

/-!
# The coherent tensor family with specified submodules

Each relation or partial operation adds its actual typed submodule to the ordinary
tensor presentation. Universal injectivity of a partial-domain inclusion identifies
its scalar extension with the image submodule, so every linear value map can be
transported by the construction of Chapter 4.
The linear family underlying a morphism can be noninvertible.
-/

open CategoryTheory
open scoped TensorProduct
universe u
noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified
open TensorRealization
open CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {k : Type u} [CommRing k]

/-- The written tensor Laws with the additional specified submodule slots of Construction 4.8. -/
structure Presentation (k : Type u) where
  totalTheory : TensorTheory.Presentation k
  Rel : Type u
  Partial : Type u
  relInputs : Rel → List totalTheory.signature.SortType
  partialArity : Partial → Arity totalTheory.signature.SortType

variable {P Q W : Presentation k}

/-- The primitive signature has all of the native relation and partial-operation names. -/
def Presentation.signature (P : Presentation k) : Signature.{u} where
  SortType := P.totalTheory.signature.SortType
  Total := P.totalTheory.signature.Total
  Rel := P.Rel
  Partial := P.Partial
  Quantity := P.totalTheory.signature.Quantity
  totalArity := P.totalTheory.signature.totalArity
  relInputs := P.relInputs
  partialArity := P.partialArity
  quantityArity := P.totalTheory.signature.quantityArity

/-- Include the total primitive vocabulary used by the written Laws. -/
def Presentation.names (P : Presentation k) : SignatureNames P.totalTheory.signature P.signature where
  onSort := id
  onTotal := id
  onQuantity := id
  onRel := P.totalTheory.fullDomain.noRelations.elim
  onPartial := P.totalTheory.fullDomain.noPartial.elim
  totalArity f := by simp [Presentation.signature]
  quantityArity q := by simp [Presentation.signature]
  relInputs r := P.totalTheory.fullDomain.noRelations.elim r
  partialArity p := P.totalTheory.fullDomain.noPartial.elim p

/-- Programs act on total primitives. Each specified submodule is named together with its typed input. -/
structure Interpretation (P Q : Presentation k) where
  program : TensorTheory.Interpretation P.totalTheory Q.totalTheory
  relation : P.Rel → Q.Rel
  partialOp : P.Partial → Q.Partial
  relationInputs : ∀ r, (P.relInputs r).map program.onSort = Q.relInputs (relation r)
  partialInputs : ∀ p, (P.partialArity p).inputs.map program.onSort = (Q.partialArity (partialOp p)).inputs
  partialOutput : ∀ p, program.onSort (P.partialArity p).output = (Q.partialArity (partialOp p)).output

/-- The actual interpreted total programs and transported diagrams. -/
def Interpretation.substitution (i : Interpretation P Q) : SpecifiedDomainSubstitution k P.signature Q.signature where
  onSort := i.program.onSort
  total f := by simpa only [Presentation.names, TensorShape.rename, List.map_id, id_eq]
    using (i.program.total f).rename Q.names
  quantity q := by simpa only [Presentation.names, TensorShape.rename, List.map_id, id_eq]
    using (i.program.quantity q).rename Q.names
  relation := i.relation
  partialOp := i.partialOp
  relationInputs := i.relationInputs
  partialInputs := i.partialInputs
  partialOutput := i.partialOutput

/-- Identity programs reindex every specified domain and value through its own name. -/
def Interpretation.id (P : Presentation k) : Interpretation P P where
  program := TensorTheory.Interpretation.identity _
  relation r := r
  partialOp p := p
  relationInputs _ := List.map_id _
  partialInputs _ := List.map_id _
  partialOutput _ := rfl

/-- Compose the typed programs and the retained names of specified submodules. -/
def Interpretation.comp (j : Interpretation Q W) (i : Interpretation P Q) : Interpretation P W where
  program := j.program.comp i.program
  relation := j.relation ∘ i.relation
  partialOp := j.partialOp ∘ i.partialOp
  relationInputs r := (List.map_map (f := i.program.onSort) (g := j.program.onSort)).symm.trans ((congrArg (List.map j.program.onSort) (i.relationInputs r)).trans (j.relationInputs _))
  partialInputs p := (List.map_map (f := i.program.onSort) (g := j.program.onSort)).symm.trans ((congrArg (List.map j.program.onSort) (i.partialInputs p)).trans (j.partialInputs _))
  partialOutput p := (congrArg j.program.onSort (i.partialOutput p)).trans (j.partialOutput _)

/-- Comparison of total programs is derivable equality, with the same relation and partial names. -/
def interpretationSetoid (P Q : Presentation k) : Setoid (Interpretation P Q) where
  r i j := i.program.Equivalent j.program ∧ i.relation = j.relation ∧ i.partialOp = j.partialOp
  iseqv := {
    refl i := ⟨(TensorTheory.interpretationSetoid _ _).refl i.program, rfl, rfl⟩
    symm h := ⟨(TensorTheory.interpretationSetoid _ _).symm h.1, h.2.1.symm, h.2.2.symm⟩
    trans h h' := ⟨(TensorTheory.interpretationSetoid _ _).trans h.1 h'.1,
      h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩ }

/-- The quotient composition uses the composition of total programs and of the two name maps. -/
instance : Category (Presentation k) where
  Hom P Q := Quotient (interpretationSetoid P Q)
  id P := Quotient.mk _ (Interpretation.id P)
  comp i j := Quotient.map₂ (fun i j => Interpretation.comp j i) (by
    intro a a' ha b b' hb
    exact ⟨Quotient.exact (show a.program.arrow ≫ b.program.arrow = a'.program.arrow ≫ b'.program.arrow
      from congrArg₂ (· ≫ ·) (Quotient.sound ha.1) (Quotient.sound hb.1)),
      by change b.relation ∘ a.relation = b'.relation ∘ a'.relation; rw [hb.2.1, ha.2.1],
      by change b.partialOp ∘ a.partialOp = b'.partialOp ∘ a'.partialOp; rw [hb.2.2, ha.2.2]⟩) i j
  id_comp i := Quotient.inductionOn i fun a => Quotient.sound
    ⟨Quotient.exact (Category.id_comp a.program.arrow), rfl, rfl⟩
  comp_id i := Quotient.inductionOn i fun a => Quotient.sound
    ⟨Quotient.exact (Category.comp_id a.program.arrow), rfl, rfl⟩
  assoc i j z := Quotient.inductionOn₃ i j z fun a b c => Quotient.sound
    ⟨Quotient.exact (Category.assoc a.program.arrow b.program.arrow c.program.arrow), rfl, rfl⟩

/-- The theory arrow represented by a given interpretation in Setting 7.1. -/
def Interpretation.arrow (i : Interpretation P Q) : P ⟶ Q := Quotient.mk _ i

/-- The specified partial domains support arbitrary coefficient extension and the written tensor Laws hold. -/
def modelProperty (P : Presentation k) (R : CommAlgCat.{u} k) :
    ObjectProperty (TensorDomainStructure.Diagrams R P.signature) :=
  fun A => A.AdmitsBaseChange ∧ ∀ l, (((P.totalTheory.law l).rename P.names).mapScalars
    (algebraMap k R)).holds A.toTensorStructure

/-- The full subcategory inherits all compatible linear maps on the native diagrams. -/
abbrev Models (P : Presentation k) (R : CommAlgCat.{u} k) := (modelProperty P R).FullSubcategory

omit [CommRing k] in
/-- Name-only substitution computes Part II renaming on every constructor. -/
private theorem expression_names {S T : Signature.{u}} (n : SignatureNames S T)
    {X Y} (e : TensorExpression k S X Y) :
    (Substitution.ofNames n).expression e = e.rename n := by
  induction e <;> simp_all only [Substitution.expression, Substitution.ofNames, TensorExpression.rename]

/-- Including the total vocabulary commutes with the written replacement programs. -/
private theorem total_square (i : Interpretation P Q) :
    i.substitution.toSubstitution.comp (Substitution.ofNames P.names) =
      (Substitution.ofNames Q.names).comp i.program.toSubstitution := by
  let j := i.substitution.toSubstitution
  refine subst_ext ?_ ?_ ?_
  · rfl
  · apply heq_of_eq
    funext f
    apply eq_of_heq
    refine (substitution_comp_total_heq _ _ f).trans ?_
    have primitive : HEq ((Substitution.ofNames (k := k) P.names).total f)
        (TensorExpression.total (sig := P.signature) (R := k) f) := cast_heq _ _
    refine (substitution_expression_heq j (congrArg TensorShape.arguments (List.map_id _)) rfl primitive).trans ?_
    have translated : HEq (j.total f) ((i.program.total f).rename Q.names) := by
      simp only [j, Interpretation.substitution, eq_mp_eq_cast, cast_heq_iff_heq]
      rfl
    exact translated.trans ((heq_of_eq (expression_names Q.names (i.program.total f)).symm).trans
      (substitution_comp_total_heq _ _ f).symm)
  · apply heq_of_eq
    funext q
    apply eq_of_heq
    refine (substitution_comp_quantity_heq _ _ q).trans ?_
    have primitive : HEq ((Substitution.ofNames (k := k) P.names).quantity q)
        (TensorExpression.quantity (sig := P.signature) (R := k) q) := cast_heq _ _
    refine (substitution_expression_heq j (congrArg TensorShape.arguments (List.map_id _)) rfl primitive).trans ?_
    have translated : HEq (j.quantity q) ((i.program.quantity q).rename Q.names) := by
      simp only [j, Interpretation.substitution, eq_mp_eq_cast, cast_heq_iff_heq]
      rfl
    exact translated.trans ((heq_of_eq (expression_names Q.names (i.program.quantity q)).symm).trans
      (substitution_comp_quantity_heq _ _ q).symm)

/-- Restriction to total primitives recovers the original model pullback. -/
private theorem total_restrict_pull (i : Interpretation P Q) (R : CommAlgCat.{u} k)
    (A : TensorStructure R Q.signature) :
    (structurePullback (i.substitution.toSubstitution.mapScalars (algebraMap k R)) A).restrict P.names =
      structurePullback (i.program.toSubstitution.mapScalars (algebraMap k R)) (A.restrict Q.names) := by
  have h := congrArg (fun z => Substitution.mapScalars z (algebraMap k R)) (total_square i)
  simp only [mapScalars_comp_subst, mapScalars_names] at h
  have h' := Functor.congr_obj (TensorTheory.context_square _ _ P.names Q.names h) A
  change structurePullback (.ofNames P.names) _ = structurePullback _ (structurePullback (.ofNames Q.names) A) at h'
  simpa only [structurePullback_ofNames] using h'

/-- Read the total Law model through the canonical inclusion of its signature. -/
private def readTotal (P : Presentation k) {R : CommAlgCat.{u} k} (A : Models P R) :
    TensorTheory.Models P.totalTheory R :=
  ⟨A.obj.toTensorStructure.restrict P.names, fun l =>
    (TensorLaw.holds_rename_iff _ _ _).mp (by
      rw [TensorLaw.rename_mapScalars]
      exact A.property.2 l)⟩

/-- Reindex all the supported diagrams and linear morphisms, and restrict to the written Laws. -/
def pullback (i : Interpretation P Q) (R : CommAlgCat.{u} k) : Models Q R ⥤ Models P R :=
  (modelProperty P R).lift ((modelProperty Q R).ι ⋙ domainPullback (i.substitution.mapScalars (algebraMap k R)))
    (fun A => ⟨domain_admits_baseChange _ A.obj A.property.1, by
      intro l
      rw [← TensorLaw.rename_mapScalars, TensorLaw.holds_rename_iff]
      change ((P.totalTheory.law l).mapScalars (algebraMap k R)).holds
        ((structurePullback (i.substitution.toSubstitution.mapScalars (algebraMap k R)) A.obj.toTensorStructure).restrict P.names)
      rw [total_restrict_pull i R]
      exact ((TensorTheory.modelPullback i.program R).obj (readTotal Q A)).property l⟩)

/-- Universal injectivity survives a further base change by the linear tower comparison. -/
private theorem admits_extended {R : Type u} [CommRing R] [Algebra k R] {K : Type u}
    {M : K → ModuleCat.{u} k} {Γ : List K} (D : Submodule k (InputTensor k M Γ))
    (hD : UniversallyInjective D.subtype) : UniversallyInjective (extendedDomain R D.subtype).subtype := by
  intro S _ _
  letI : Algebra k S := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
  letI : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq' rfl
  let q := LinearEquiv.ofInjective (extendDomainMap R D.subtype) (extendDomainMap_injective D.subtype hD)
  let m := inputTensorBaseChange k M R Γ
  have eqMaps : (extendedDomain R D.subtype).subtype.comp q.toLinearMap =
      m.toLinearMap.comp (D.subtype.baseChange R) := rfl
  have H := congrArg (fun a => LinearMap.baseChange S a) eqMaps
  simp only [LinearMap.baseChange_comp] at H
  intro x y hxy
  obtain ⟨x, rfl⟩ := (q.baseChange R S _ _).surjective x
  obtain ⟨y, rfl⟩ := (q.baseChange R S _ _).surjective y
  apply congrArg (q.baseChange R S _ _)
  apply (TensorRealization.scalarTower (k := k) (R := R) (S := S)).injective
  apply hD S
  have hxy' := ((DFunLike.congr_fun H x).symm.trans hxy).trans (DFunLike.congr_fun H y)
  have hin := (m.baseChange R S _ _).injective hxy'
  exact ((DFunLike.congr_fun (scalarTower_natural D.subtype) x).symm.trans
    (congrArg (TensorRealization.scalarTower (k := k) (R := R) (S := S)) hin)).trans
      (DFunLike.congr_fun (scalarTower_natural D.subtype) y)

/-- Scalar extension preserves universal injectivity of each entire specified native domain. -/
theorem specifiedDomain_admits_extended {R : Type u} [CommRing R] [Algebra k R] {K : Type u}
    {M : K → ModuleCat.{u} k} {Γ : List K} (D : Submodule k (InputTensor k M Γ))
    (hD : UniversallyInjective D.subtype) : UniversallyInjective (extendedDomain R D.subtype).subtype :=
  admits_extended (R := R) D hD

/-- The actual coefficient extension on partial values, including every compatible linear map. -/
def coefficientChange (P : Presentation k) {R S : CommAlgCat.{u} k} (f : R ⟶ S) : Models P R ⥤ Models P S := by
  letI := f.hom.toRingHom.toAlgebra
  exact {
    obj := fun A => ⟨TensorDomainStructure.extend S A.obj A.property.1, ⟨fun p => admits_extended (A.obj.dom p) (A.property.1 p), by
      intro l
      have h := tensorLaw_holds_baseChange (R := S) (A.property.2 l)
      have c : (algebraMap R S).comp (algebraMap k R) = algebraMap k S := RingHom.ext fun x => f.hom.commutes x
      rw [RealizationFamilies.tensorLaw_mapScalars_comp, c] at h
      exact h⟩⟩
    map := fun {A B} h => ObjectProperty.homMk (TensorDomainStructure.extendHom S A.property.1 B.property.1 h.hom)
    map_id := fun A => ObjectProperty.hom_ext _
      (TensorDomainStructure.extendHom_id S A.property.1)
    map_comp := fun {A B C} g h => ObjectProperty.hom_ext _
      (TensorDomainStructure.extendHom_comp S A.property.1 B.property.1 C.property.1 g.hom h.hom) }

/-- The comparison with the scalar unit acts by the actual Part II isomorphism on diagrams. -/
def scalarUnit (P : Presentation k) (R : CommAlgCat.{u} k) : coefficientChange P (𝟙 R) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A => (modelProperty P R).isoMk (TensorDomainStructure.domainScalarUnit A.obj A.property.1))
    (by
      intro A B h
      apply ObjectProperty.hom_ext
      apply TensorDomainStructure.hom_ext
      intro s
      exact congrArg (fun m => TensorStructure.Hom.onSort m s)
        ((scalarUnitNatIso R P.signature).hom.naturality (TensorDomainStructure.forgetHom h.hom)))

section ScalarTower

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] [Algebra R S]
  [IsScalarTower k R S] {K : Type u} (M : K → ModuleCat.{u} k) (Γ : List K)

/-- Compare iterated and direct extensions at each input position. -/
private def towerInputs :
    InputTensor S (extendCarriers R (extendCarriers k M R) S) Γ ≃ₗ[S]
      InputTensor S (extendCarriers k M S) Γ :=
  PiTensorProduct.congr fun i : TensorPosition Γ =>
    TensorRealization.scalarTower (k := k) (R := R) (S := S) (M := M i.1)

/-- On unit pure tensors the carrier tower commutes with the two changes of the input tensor. -/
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
/-- The two extended inclusions agree at each scalar-extended native domain point. -/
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

/-- The carrier tower takes the iterated image onto the direct image for every submodule. -/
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

/-- On the full image submodule, the tower carries iterated values to direct values. -/
private theorem towerDomain_value {V : Type u} [AddCommGroup V] [Module k V]
    (D : Submodule k (InputTensor k M Γ)) (v : D →ₗ[k] V) (h : UniversallyInjective D.subtype)
    (x : extendedDomain S (extendedDomain R D.subtype).subtype) (y : extendedDomain S D.subtype)
    (hy : towerInputs M Γ x.val = y.val) :
    TensorRealization.scalarTower (extendTypedPartial S _ (extendTypedPartial R _ v h) (admits_extended D h) x) =
      extendTypedPartial S _ v h y := by
  let q := (extendDomainMap R D.subtype).rangeRestrict
  obtain ⟨w, hw⟩ := x.property
  obtain ⟨z, rfl⟩ := (show Function.Surjective (q.baseChange S) from
    LinearMap.lTensor_surjective S (LinearMap.surjective_rangeRestrict _)) w
  have evalAt {a b : Type u} [AddCommGroup a] [Module S a] [AddCommGroup b] [Module S b]
      {m : a →ₗ[S] b} {t : LinearMap.range m} {z : a} (eq : m z = t.val) :
      t = m.rangeRestrict z := Subtype.ext eq.symm
  have eqy := (towerDomain_point D z).symm.trans ((congrArg (towerInputs (R := R) (S := S) M Γ) hw).trans hy)
  have hx : extendTypedPartial S _ (extendTypedPartial R _ v h) (admits_extended D h) x =
      (extendTypedPartial R _ v h).baseChange S (q.baseChange S z) :=
    (congrArg _ (evalAt hw)).trans (extendTypedPartial_apply _ _ _ _)
  have hy' : extendTypedPartial S _ v h y = v.baseChange S (TensorRealization.scalarTower z) :=
    (congrArg _ (evalAt eqy)).trans (extendTypedPartial_apply _ _ _ _)
  rw [hx, hy']
  have comp : (extendTypedPartial R _ v h).comp q = v.baseChange R :=
    LinearMap.ext fun d => extendTypedPartial_apply D.subtype v h d
  have eqS := congrArg (fun a => LinearMap.baseChange S a) comp
  simp only [LinearMap.baseChange_comp] at eqS
  exact (congrArg (TensorRealization.scalarTower (k := k) (R := R) (S := S))
    (DFunLike.congr_fun eqS z)).trans (DFunLike.congr_fun (scalarTower_natural v) z)

end ScalarTower

/-- Lift the carrier scalar-tower map and its inverse to the actual relation and partial diagrams. -/
def scalarTower (P : Presentation k) {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T) :
    coefficientChange P f ⋙ coefficientChange P g ≅ coefficientChange P (f ≫ g) := by
  letI := f.hom.toRingHom.toAlgebra
  letI := g.hom.toRingHom.toAlgebra
  letI := (f ≫ g).hom.toRingHom.toAlgebra
  letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let component (A : Models P R) :
      ((coefficientChange P f ⋙ coefficientChange P g).obj A) ≅ (coefficientChange P (f ≫ g)).obj A := by
    let e := structureScalarTower (R := S) (S := T) A.obj.toTensorStructure
    let E := ((coefficientChange P f ⋙ coefficientChange P g).obj A).obj
    let N := ((coefficientChange P (f ≫ g)).obj A).obj
    have forwardRel (r : P.Rel) (x : E.rel r) := (towerDomain_mem (A.obj.rel r) x.val).mp x.property
    have forwardDom (p : P.Partial) (x : E.dom p) := (towerDomain_mem (A.obj.dom p) x.val).mp x.property
    have backward (Γ : List P.signature.SortType) (D : Submodule R (InputTensor R A.obj.carrier Γ))
        (x : extendedDomain T D.subtype) :
        (towerInputs (R := S) (S := T) A.obj.carrier Γ).symm x.val ∈
          extendedDomain T (extendedDomain S D.subtype).subtype := by
      apply (towerDomain_mem D _).mpr
      rw [LinearEquiv.apply_symm_apply]
      exact x.property
    refine (modelProperty P T).isoMk {
      hom := TensorDomainStructure.homOfLinearMaps e.hom forwardRel forwardDom
        (fun p x => towerDomain_value (A.obj.dom p) (A.obj.partialValue p) (A.property.1 p) x _ rfl)
      inv := TensorDomainStructure.homOfLinearMaps e.inv
        (fun r => backward _ (A.obj.rel r)) (fun p => backward _ (A.obj.dom p)) ?_
      hom_inv_id := TensorDomainStructure.hom_ext fun s => congrArg (fun m => TensorStructure.Hom.onSort m s) e.hom_inv_id
      inv_hom_id := TensorDomainStructure.hom_ext fun s => congrArg (fun m => TensorStructure.Hom.onSort m s) e.inv_hom_id }
    intro p x
    apply (TensorRealization.scalarTower (k := R) (R := S) (S := T)).injective
    change TensorRealization.scalarTower (TensorRealization.scalarTower.symm (N.partialValue p x)) = _
    rw [LinearEquiv.apply_symm_apply]
    exact (towerDomain_value (A.obj.dom p) (A.obj.partialValue p) (A.property.1 p) _ x
      ((towerInputs (R := S) (S := T) A.obj.carrier _).apply_symm_apply x.val)).symm
  exact NatIso.ofComponents component (by
    intro A B h
    apply ObjectProperty.hom_ext
    apply TensorDomainStructure.hom_ext
    intro s
    exact congrArg (fun m => TensorStructure.Hom.onSort m s)
      ((scalarTowerNatIso (k := R) (R := S) (S := T) P.signature).hom.naturality
        (TensorDomainStructure.forgetHom h.hom)))

/-- Setting 7.1: reduce equality of the total tensor structure to its carriers and primitive values before adding specified domains. -/
private theorem tensorStructure_ext {R : Type u} [CommRing R] {S : Signature.{u}}
    {A B : TensorStructure R S} (hc : A.carrier = B.carrier)
    (ht : HEq A.total B.total) (hq : HEq A.quantity B.quantity) : A = B := by
  cases A
  cases B
  cases hc
  cases ht
  cases hq
  rfl

omit [CommRing k] in
/-- On the total signature, the canonical inclusion retains the original operation tables. -/
private theorem restrict_raw {R : Type u} [CommRing R] (P : Presentation k) (A : TensorStructure R P.signature) :
    A.restrict P.names = (⟨A.carrier, A.total, A.quantity⟩ : TensorStructure R P.totalTheory.signature) := by
  refine tensorStructure_ext ?_ ?_ ?_
  · rfl
  · apply heq_of_eq
    funext f
    apply MultilinearMap.ext
    intro x
    rw [TensorStructure.restrict_total_apply]
    change cast _ (A.total f (reindexedTensorArguments id A.carrier _ x)) = A.total f x
    rw [renamed_id]
    rfl
  · apply heq_of_eq
    funext q
    apply MultilinearMap.ext
    intro x
    rw [TensorStructure.restrict_quantity_apply]
    change cast _ (A.quantity q (reindexedTensorArguments id A.carrier _ x)) = A.quantity q x
    rw [renamed_id]
    rfl

omit [CommRing k] in
/-- Keeping the total data detects equality of primitive tensor structures. -/
private theorem restrict_injective {R : Type u} [CommRing R] (P : Presentation k) :
    Function.Injective (fun A : TensorStructure R P.signature => A.restrict P.names) := by
  intro A B h
  change A.restrict P.names = B.restrict P.names at h
  rw [restrict_raw, restrict_raw] at h
  exact congrArg (fun Z : TensorStructure R P.totalTheory.signature =>
    (⟨Z.carrier, Z.total, Z.quantity⟩ : TensorStructure R P.signature)) h

/-- The forgetful operation from specified models commutes with pullback. -/
private theorem readTotal_pull (i : Interpretation P Q) {R : CommAlgCat.{u} k} (A : Models Q R) :
    readTotal P ((pullback i R).obj A) = (TensorTheory.modelPullback i.program R).obj (readTotal Q A) := by
  apply ObjectProperty.FullSubcategory.ext
  exact total_restrict_pull i R A.obj.toTensorStructure

/-- Carrier families detect equality of arrows after identifying their endpoint models. -/
private theorem modelHom_heq {P : Presentation k} {R : CommAlgCat.{u} k}
    {A B C D : Models P R} (ha : A = C) (hb : B = D) {f : A ⟶ B} {g : C ⟶ D}
    (h : HEq f.hom.val g.hom.val) : HEq f g := by
  subst C D
  exact heq_of_eq (ObjectProperty.hom_ext _ (Subtype.ext (eq_of_heq h)))

/-- Two model-valued functors agree when their objects and the sort families of their maps agree. -/
private theorem modelFunctor_ext_heq {D : Type*} [Category* D] {P : Presentation k}
    {R : CommAlgCat.{u} k} {F G : D ⥤ Models P R} (ho : ∀ A, F.obj A = G.obj A)
    (hm : ∀ {A B : D} (f : A ⟶ B), HEq (F.map f).hom.val (G.map f).hom.val) : F = G :=
  Functor.hext ho fun A B f => modelHom_heq (ho A) (ho B) (hm f)

/-- The sort family of a pulled-back map reads the original map at each translated sort. -/
private theorem pullback_map_vals (i : Interpretation P Q) (R : CommAlgCat.{u} k)
    {A B : Models Q R} (f : A ⟶ B) :
    ((pullback i R).map f).hom.val = fun s => f.hom.val (i.program.onSort s) := rfl

/-- To compare transported pure tensors, it suffices to compare entries at original occurrences. -/
private theorem inputs_pure {R : Type u} [CommRing R] {S T : Signature.{u}}
    (A : TensorStructure R T) (f : S.SortType → T.SortType) {Γ : List S.SortType}
    {Δ : List T.SortType} (e : Γ.map f = Δ)
    (x : (j : TensorPosition Γ) → A.carrier (f j.1)) (y : (j : TensorPosition Δ) → A.carrier j.1)
    (h : ∀ {s} (v : Var Γ s), y ⟨f s, Renaming.castContext e (v.mapSorts f)⟩ = x ⟨s,v⟩) :
    domainInputs (S := S) A f Γ Δ e (PiTensorProduct.tprod R x) = PiTensorProduct.tprod R y := by
  subst Δ
  change renamedArgumentsEquiv (S := S) A f Γ (PiTensorProduct.tprod R x) = _
  rw [renamedArgumentsEquiv_tprod]
  apply congrArg (PiTensorProduct.tprod R)
  funext ⟨t,v⟩
  refine Var.forall_mapSorts f (P := fun v => renameArguments (S := S) A f Γ x ⟨_,v⟩ = y ⟨_,v⟩) ?_ v
  intro s v
  exact (renameArguments_mapSorts (S := S) A f v x).trans (h v).symm

/-- The inverse context transport restores each variable occurrence. -/
private theorem cast_back {K : Type u} {Γ Δ : List K} (h : Γ = Δ) {s : K} (v : Var Γ s) :
    Renaming.castContext h.symm (Renaming.castContext h v) = v := by cases h; rfl

/-- Reindexing by the identity acts trivially on the entire input tensor. -/
private theorem inputs_identity {R : Type u} [CommRing R] {S : Signature.{u}}
    (A : TensorStructure R S) (Γ : List S.SortType) (x : InputTensor R A.carrier Γ) :
    domainInputs (S := S) A id Γ Γ (List.map_id Γ) x = x := by
  have maps : (domainInputs (S := S) A id Γ Γ (List.map_id Γ)).toLinearMap = LinearMap.id := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro y
    refine inputs_pure (S := S) A id (List.map_id Γ) y y ?_
    intro s v
    rw [congrFun (congrFun (@Renaming.mapSorts_id_eq_castContext S.SortType Γ) s) v]
    rw [cast_back (List.map_id Γ).symm]
    rfl
  exact DFunLike.congr_fun maps x

/-- Reindexing an input tensor through two lists equals reindexing through their composite. -/
private theorem inputs_comp {R : Type u} [CommRing R] {S T W : Signature.{u}}
    (A : TensorStructure R W) (j : Substitution R T W) (f : S.SortType → T.SortType)
    {Γ : List S.SortType} {Δ : List T.SortType} {Θ : List W.SortType}
    (e : Γ.map f = Δ) (h : Δ.map j.onSort = Θ) (c : Γ.map (j.onSort ∘ f) = Θ)
    (x : InputTensor R (A.carrier ∘ j.onSort ∘ f) Γ) :
    domainInputs (S := T) A j.onSort Δ Θ h (domainInputs (S := S) (structurePullback j A) f Γ Δ e x) =
      domainInputs (S := S) A (j.onSort ∘ f) Γ Θ c x := by
  cases e
  cases h
  have maps : (domainInputs (S := T) A j.onSort _ _ rfl).toLinearMap.comp
      (domainInputs (S := S) (structurePullback j A) f Γ _ rfl).toLinearMap =
      (domainInputs (S := S) A (j.onSort ∘ f) Γ _ c).toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    let y := renameArguments (S := S) (structurePullback j A) f Γ x
    let z := renameArguments A j.onSort (Γ.map f) y
    change renamedArgumentsEquiv A j.onSort _ (renamedArgumentsEquiv (S := S) (structurePullback j A) f _ (PiTensorProduct.tprod R x)) =
      domainInputs (S := S) A (j.onSort ∘ f) _ _ c (PiTensorProduct.tprod R x)
    rw [renamedArgumentsEquiv_tprod]
    refine (renamedArgumentsEquiv_tprod (S := T) A j.onSort _ y).trans ?_
    symm
    refine inputs_pure (S := S) A (j.onSort ∘ f) c x z ?_
    intro s v
    have hv : Renaming.castContext c (v.mapSorts (j.onSort ∘ f)) = (v.mapSorts f).mapSorts j.onSort := by
      rw [← Renaming.castContext_mapSorts_twice f j.onSort v]
      exact cast_back List.map_map _
    rw [hv]
    exact (renameArguments_mapSorts A j.onSort (v.mapSorts f) y).trans
      (renameArguments_mapSorts (S := S) (structurePullback j A) f v x)
  exact DFunLike.congr_fun maps x

/-- The two output transports collapse to the transport along the composite equality. -/
private theorem output_comp {R : Type u} [CommRing R] {K L : Type u} (M : L → ModuleCat.{u} R)
    (g : K → L) {s t : K} {u : L} (h : s = t) (h' : g t = u) (x : M u) :
    (eqToIso (congrArg (M ∘ g) h.symm)).hom ((eqToIso (congrArg M h'.symm)).hom x) =
      (eqToIso (congrArg M ((congrArg g h).trans h').symm)).hom x := by
  subst t u
  rfl

/-- Native specified-domain input reindexing composes along the original names. -/
theorem domainInputs_comp {R : Type u} [CommRing R] {S T W : Signature.{u}}
    (A : TensorStructure R W) (j : Substitution R T W) (f : S.SortType → T.SortType)
    {Γ : List S.SortType} {Δ : List T.SortType} {Θ : List W.SortType}
    (e : Γ.map f = Δ) (h : Δ.map j.onSort = Θ) (c : Γ.map (j.onSort ∘ f) = Θ)
    (x : InputTensor R (A.carrier ∘ j.onSort ∘ f) Γ) :
    domainInputs (S := T) A j.onSort Δ Θ h (domainInputs (S := S) (structurePullback j A) f Γ Δ e x) =
      domainInputs (S := S) A (j.onSort ∘ f) Γ Θ c x :=
  inputs_comp A j f e h c x

/-- The original specified value transports agree with the composite carrier equality. -/
theorem domainOutputTransport_comp {R : Type u} [CommRing R] {K L : Type u} (M : L → ModuleCat.{u} R)
    (g : K → L) {s t : K} {u : L} (h : s = t) (h' : g t = u) (x : M u) :
    (eqToIso (congrArg (M ∘ g) h.symm)).hom ((eqToIso (congrArg M h'.symm)).hom x) =
      (eqToIso (congrArg M ((congrArg g h).trans h').symm)).hom x :=
  output_comp M g h h' x

/-- The identity interpretation preserves relation submodules, partial domains and values pointwise. -/
theorem theory_identity (P : Presentation k) (R : CommAlgCat.{u} k) :
    pullback (.id P) R = 𝟭 _ := by
  have ho (A : Models P R) : (pullback (.id P) R).obj A = A := by
    let L := ((pullback (.id P) R).obj A).obj
    have ht : L.toTensorStructure = A.obj.toTensorStructure := by
      apply restrict_injective P
      exact congrArg ObjectProperty.FullSubcategory.obj ((readTotal_pull (.id P) A).trans
        (Functor.congr_obj (modelPullback_identity P.totalTheory R) (readTotal P A)))
    have hr : L.rel = A.obj.rel := by
      funext r
      exact Submodule.ext fun x => iff_of_eq (congrArg (fun z => z ∈ A.obj.rel r)
        (inputs_identity A.obj.toTensorStructure _ x))
    have hd : L.dom = A.obj.dom := by
      funext p
      exact Submodule.ext fun x => iff_of_eq (congrArg (fun z => z ∈ A.obj.dom p)
        (inputs_identity A.obj.toTensorStructure _ x))
    apply ObjectProperty.FullSubcategory.ext
    refine domainData_ext ht (heq_of_eq hr) (heq_of_eq hd) ?_
    apply domainValues_heq (X := fun p : P.Partial => InputTensor R L.carrier (P.partialArity p).inputs)
      (Y := fun p : P.Partial => (L.carrier (P.partialArity p).output : Type u)) (v := L.partialValue)
      (w := A.obj.partialValue) hd
    intro p x y hxy
    apply congrArg (A.obj.partialValue p)
    apply Subtype.ext
    exact (inputs_identity A.obj.toTensorStructure _ x.val).trans hxy
  exact Functor.hext ho fun A B _ => modelHom_heq (ho A) (ho B) HEq.rfl

/-- Reading the total Law model identifies the tensor structures of successive and composite pullback. -/
private theorem theoryComposition_total (i : Interpretation P Q) (j : Interpretation Q W)
    (R : CommAlgCat.{u} k) (A : Models W R) :
    ((pullback i R).obj ((pullback j R).obj A)).obj.toTensorStructure =
      ((pullback (j.comp i) R).obj A).obj.toTensorStructure := by
  apply restrict_injective P
  have he : readTotal P ((pullback i R).obj ((pullback j R).obj A)) =
      readTotal P ((pullback (j.comp i) R).obj A) :=
    (readTotal_pull i _).trans
      ((congrArg (TensorTheory.modelPullback i.program R).obj (readTotal_pull j A)).trans
        ((Functor.congr_obj (modelPullback_comp i.program j.program R) (readTotal W A)).trans
          (readTotal_pull (j.comp i) A).symm))
  exact congrArg ObjectProperty.FullSubcategory.obj he

/-- Successive and composite pullback give the same relation submodules, partial domains and values. -/
private theorem theoryComposition_obj (i : Interpretation P Q) (j : Interpretation Q W)
    (R : CommAlgCat.{u} k) (A : Models W R) :
    (pullback i R).obj ((pullback j R).obj A) = (pullback (j.comp i) R).obj A := by
  let L := ((pullback i R).obj ((pullback j R).obj A)).obj
  let N := ((pullback (j.comp i) R).obj A).obj
  let js := (j.substitution.mapScalars (algebraMap k R)).toSubstitution
  have hr : L.rel = N.rel := by
    funext r
    apply Submodule.ext
    intro x
    exact iff_of_eq (congrArg (fun z => z ∈ A.obj.rel (j.relation (i.relation r)))
      (inputs_comp (S := P.signature) A.obj.toTensorStructure js i.program.onSort (i.relationInputs r)
        (j.relationInputs _) ((j.comp i).relationInputs r) x))
  have hd : L.dom = N.dom := by
    funext p
    apply Submodule.ext
    intro x
    exact iff_of_eq (congrArg (fun z => z ∈ A.obj.dom (j.partialOp (i.partialOp p)))
      (inputs_comp (S := P.signature) A.obj.toTensorStructure js i.program.onSort (i.partialInputs p)
        (j.partialInputs _) ((j.comp i).partialInputs p) x))
  apply ObjectProperty.FullSubcategory.ext
  refine domainData_ext (theoryComposition_total i j R A) (heq_of_eq hr) (heq_of_eq hd) ?_
  apply domainValues_heq (X := fun p : P.Partial => InputTensor R L.carrier (P.partialArity p).inputs)
    (Y := fun p : P.Partial => (L.carrier (P.partialArity p).output : Type u)) (v := L.partialValue)
    (w := N.partialValue) hd
  intro p x y hxy
  refine (output_comp A.obj.carrier j.program.onSort (i.partialOutput p) (j.partialOutput _) _).trans ?_
  apply congrArg (fun z => (eqToIso (congrArg A.obj.carrier ((j.comp i).partialOutput p).symm)).hom z)
  apply congrArg (A.obj.partialValue _)
  apply Subtype.ext
  exact (inputs_comp A.obj.toTensorStructure js i.program.onSort (i.partialInputs p)
    (j.partialInputs _) ((j.comp i).partialInputs p) x.val).trans (congrArg _ hxy)

/-- Successive pullback agrees on total programs, on reindexed submodules and on their linear values. -/
theorem theory_composition (i : Interpretation P Q) (j : Interpretation Q W) (R : CommAlgCat.{u} k) :
    pullback j R ⋙ pullback i R = pullback (j.comp i) R := by
  apply modelFunctor_ext_heq (theoryComposition_obj i j R)
  intro A B f
  simp only [Functor.comp_map, pullback_map_vals]
  rfl

/-- Programs and the two diagram names determine a substitution; the arity witnesses are proofs. -/
private theorem substitution_ext {R : Type u} {S T : Signature.{u}}
    {i j : SpecifiedDomainSubstitution R S T} (h : i.toSubstitution = j.toSubstitution)
    (hr : i.relation = j.relation) (hd : i.partialOp = j.partialOp) : i = j := by
  cases i
  cases j
  cases h
  cases hr
  cases hd
  rfl

/-- The pure-tensor interchange from Proposition 4.10 includes every specified diagram and linear arrow. -/
theorem coefficient_square (i : Interpretation P Q) {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    pullback i R ⋙ coefficientChange P f = coefficientChange Q f ⋙ pullback i S := by
  letI := f.hom.toRingHom.toAlgebra
  have c : (algebraMap R S).comp (algebraMap k R) = algebraMap k S :=
    RingHom.ext fun x => f.hom.commutes x
  have m : (i.substitution.mapScalars (algebraMap k R)).mapScalars (algebraMap R S) =
      i.substitution.mapScalars (algebraMap k S) := by
    refine substitution_ext ?_ ?_ ?_
    · exact (mapScalars_tower i.substitution.toSubstitution (algebraMap k R) (algebraMap R S)).trans
        (congrArg i.substitution.toSubstitution.mapScalars c)
    · rfl
    · rfl
  have ho (A : Models Q R) : (coefficientChange P f).obj ((pullback i R).obj A) =
      (pullback i S).obj ((coefficientChange Q f).obj A) := by
    apply ObjectProperty.FullSubcategory.ext
    exact (domain_coefficient_square (R := S) (i.substitution.mapScalars _) A.obj A.property.1).trans
      (congrArg (fun n => domainStructure n _) m)
  exact Functor.hext ho fun A B _ => modelHom_heq (ho A) (ho B) HEq.rfl

/-- A derivable comparison on total programs descends to specified diagrams with the same names. -/
private theorem pullback_equivalent (i j : Interpretation P Q)
    (h : (interpretationSetoid P Q).r i j) (R : CommAlgCat.{u} k) : pullback i R = pullback j R := by
  have he := TensorTheory.modelPullback_eq i.program j.program h.1 R
  have ht (A : Models Q R) : ((pullback i R).obj A).obj.toTensorStructure =
      ((pullback j R).obj A).obj.toTensorStructure := by
    apply restrict_injective P
    exact congrArg ObjectProperty.FullSubcategory.obj ((readTotal_pull i A).trans
      ((Functor.congr_obj he (readTotal Q A)).trans (readTotal_pull j A).symm))
  have ho (A : Models Q R) : (pullback i R).obj A = (pullback j R).obj A := by
    apply ObjectProperty.FullSubcategory.ext
    apply domainData_ext (ht A)
    all_goals
      obtain ⟨⟨⟨f,t,q⟩,w⟩,a,b,ha,hb,hv⟩ := i
      obtain ⟨⟨⟨g,t',q'⟩,w'⟩,a',b',ha',hb',hv'⟩ := j
      obtain ⟨⟨cmp⟩,hr,hp⟩ := h
      have hs : f = g := cmp.sorts
      change a = a' at hr
      change b = b' at hp
      subst g a' b'
      rfl
  apply Functor.hext ho
  intro A B m
  apply modelHom_heq (ho A) (ho B)
  change HEq (fun s => m.hom.val (i.program.onSort s)) (fun s => m.hom.val (j.program.onSort s))
  rw [h.1.some.sorts]

/-- The two tower comparisons for three algebra maps agree. -/
private theorem modelScalar_assoc (P : Presentation k) {R S T U : CommAlgCat.{u} k}
    (f : R ⟶ S) (g : S ⟶ T) (h : T ⟶ U) :
    Functor.whiskerRight (scalarTower P f g).hom (coefficientChange P h) ≫
        (scalarTower P (f ≫ g) h).hom =
      (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (coefficientChange P f) (scalarTower P g h).hom ≫
          (scalarTower P f (g ≫ h)).hom := by
  letI : Algebra R S := f.hom.toRingHom.toAlgebra
  letI : Algebra S T := g.hom.toRingHom.toAlgebra
  letI : Algebra T U := h.hom.toRingHom.toAlgebra
  letI : Algebra R T := (g.hom.toRingHom.comp f.hom.toRingHom).toAlgebra
  letI : Algebra S U := (h.hom.toRingHom.comp g.hom.toRingHom).toAlgebra
  letI : Algebra R U := (h.hom.toRingHom.comp (g.hom.toRingHom.comp f.hom.toRingHom)).toAlgebra
  letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower S T U := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R S U := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R T U := IsScalarTower.of_algebraMap_eq' rfl
  apply NatTrans.ext
  funext A
  apply ObjectProperty.hom_ext
  apply TensorDomainStructure.hom_ext
  intro s
  exact congrArg (fun m => TensorStructure.Hom.onSort m s)
    (structureScalarTower_three (k := R) (R := S) (S := T) (T := U) A.obj.toTensorStructure)

/-- The first identity algebra map gives the scalar unit comparison. -/
private theorem modelScalar_id_comp (P : Presentation k) {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    (scalarTower P (𝟙 R) f).hom =
      Functor.whiskerRight (scalarUnit P R).hom (coefficientChange P f) ≫
        (Functor.leftUnitor _).hom := by
  letI : Algebra R S := f.hom.toRingHom.toAlgebra
  apply NatTrans.ext
  funext A
  apply ObjectProperty.hom_ext
  apply TensorDomainStructure.hom_ext
  intro s
  exact congrArg (fun m => TensorStructure.Hom.onSort m s)
    (structureScalarTower_leftUnit (k := R) (R := S) A.obj.toTensorStructure)

/-- The second identity algebra map gives the scalar unit comparison. -/
private theorem modelScalar_comp_id (P : Presentation k) {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    (scalarTower P f (𝟙 S)).hom =
      Functor.whiskerLeft (coefficientChange P f) (scalarUnit P S).hom ≫
        (Functor.rightUnitor _).hom := by
  letI : Algebra R S := f.hom.toRingHom.toAlgebra
  apply NatTrans.ext
  funext A
  apply ObjectProperty.hom_ext
  apply TensorDomainStructure.hom_ext
  intro s
  exact congrArg (fun m => TensorStructure.Hom.onSort m s)
    (structureScalarTower_rightUnit (k := R) (R := S) A.obj.toTensorStructure)

/-- The coefficient pseudofunctor on all models of a fixed presentation. -/
private def modelCoefficients (P : Presentation k) :
    Pseudofunctor (LocallyDiscrete (CommAlgCat.{u} k)) Cat := by
  refine LocallyDiscrete.mkPseudofunctor
    (fun R => Cat.of (Models P R))
    (fun f => (coefficientChange P f).toCatHom)
    (fun R => Cat.Hom.isoMk (scalarUnit P R))
    (fun f g => Cat.Hom.isoMk (scalarTower P f g).symm) ?_ ?_ ?_
  · intro R S T U f g h
    ext1
    let e₁ := scalarTower P (f ≫ g) h
    let e₂ := Functor.isoWhiskerRight (scalarTower P f g) (coefficientChange P h)
    let e₃ := Functor.isoWhiskerLeft (coefficientChange P f) (scalarTower P g h)
    let e₄ := scalarTower P f (g ≫ h)
    change e₁.inv ≫ e₂.inv ≫ (Functor.associator _ _ _).hom ≫ e₃.hom ≫ e₄.hom = _
    have coherence : e₂.hom ≫ e₁.hom = (Functor.associator _ _ _).hom ≫ e₃.hom ≫ e₄.hom :=
      modelScalar_assoc P f g h
    have rearranged : e₃.hom ≫ e₄.hom =
        (Functor.associator _ _ _).inv ≫ e₂.hom ≫ e₁.hom := by
      rw [coherence]
      simp
    simp [rearranged]
  · intro R S f
    ext1
    let e₁ := scalarTower P (𝟙 R) f
    let e₂ := Functor.isoWhiskerRight (scalarUnit P R) (coefficientChange P f)
    let e₃ := (coefficientChange P f).leftUnitor
    change e₁.inv ≫ e₂.hom ≫ e₃.hom = _
    have coherence : e₁.hom = e₂.hom ≫ e₃.hom := modelScalar_id_comp P f
    simp [← coherence]
  · intro R S f
    ext1
    let e₁ := scalarTower P f (𝟙 S)
    let e₂ := Functor.isoWhiskerLeft (coefficientChange P f) (scalarUnit P S)
    let e₃ := (coefficientChange P f).rightUnitor
    change e₁.inv ≫ e₂.hom ≫ e₃.hom = _
    have coherence : e₁.hom = e₂.hom ≫ e₃.hom := modelScalar_comp_id P f
    simp [← coherence]

/-- Setting 7.1: use the canonical model pullback on quotient theories, keeping the actual selected interpretation. -/
private def quotientModelPullback {P Q : Presentation k} (i : P ⟶ Q) (R : CommAlgCat.{u} k) :
    Models Q R ⥤ Models P R :=
  Quotient.liftOn i (fun j => pullback j R) (fun x y h => pullback_equivalent x y h R)

/-- Setting 7.1: assemble the coefficient and interpretation rows for specified-domain tensor models from their concrete pullbacks. -/
def tensorRows (k : Type u) [CommRing k] :
    TheoryRows (CommAlgCat.{u} k) (Presentation k)ᵒᵖ where
  coeff P := modelCoefficients P.unop
  pull R {X Y} i := (quotientModelPullback i.unop R).toCatHom
  pull_id R P := Cat.ext (theory_identity P.unop R)
  pull_comp R {X Y Z} f g := by
    apply Cat.ext
    exact Quotient.inductionOn₂ (motive := fun a b => quotientModelPullback (a ≫ b) R =
      quotientModelPullback b R ⋙ quotientModelPullback a R) g.unop f.unop
      (fun i j => (theory_composition i j R).symm)
  square {R S} f {X Y} i := by
    apply Cat.ext
    exact Quotient.inductionOn i.unop (fun j => coefficient_square j f)

/-- Evaluation at a sort detects equality transport as identity whenever the
two model structures have the same underlying module at that sort. -/
private def sortEvaluation (P : Presentation k) (R : CommAlgCat.{u} k) (s : P.signature.SortType) :
    Models P R ⥤ ModuleCat.{u} R where
  obj M := M.obj.carrier s
  map h := ModuleCat.ofHom ((h.hom.val s).hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Setting 7.1: faithful evaluation at every sort detects equality of model morphisms, including their specified-domain structure. -/
private theorem sortEvaluation_ext {P : Presentation k} {R : CommAlgCat.{u} k}
    {M N : Models P R} {a b : M ⟶ N} (h : ∀ s, (sortEvaluation P R s).map a =
      (sortEvaluation P R s).map b) : a = b := by
  apply ObjectProperty.hom_ext
  apply TensorDomainStructure.hom_ext
  intro s
  exact congrArg ModuleCat.Hom.hom (h s)

/-- Setting 7.1: interpretation pullback reads a morphism at exactly the translated sort. -/
private theorem pullSortMap {P Q : Presentation k} (i : Interpretation P Q) (R : CommAlgCat.{u} k)
    {M N : Models Q R} (h : M ⟶ N) (s : P.signature.SortType) :
    (sortEvaluation P R s).map ((pullback i R).map h) =
      (sortEvaluation Q R (i.program.onSort s)).map h := rfl

/-- Setting 7.1: the coefficient-unit comparison evaluates to the tensor extension unit at each sort. -/
private theorem unitSortMap (P : Presentation k) (R : CommAlgCat.{u} k)
    (M : Models P R) (s : P.signature.SortType) :
    (sortEvaluation P R s).map ((scalarUnit P R).hom.app M) =
      ModuleCat.ofHom (TensorRealization.scalarUnit (k := R) (M := M.obj.carrier s)).toLinearMap := rfl

/-- Setting 7.1: evaluate the inverse coefficient-composition comparison using the scalar-extension tower map. -/
private theorem towerInvSortMap (P : Presentation k) {R S U : CommAlgCat.{u} k}
    (f : R ⟶ S) (g : S ⟶ U) (M : Models P R) (s : P.signature.SortType) :
    letI : Algebra R S := f.hom.toRingHom.toAlgebra
    letI : Algebra S U := g.hom.toRingHom.toAlgebra
    letI : Algebra R U := (f ≫ g).hom.toRingHom.toAlgebra
    letI : IsScalarTower R S U := IsScalarTower.of_algebraMap_eq fun _ => rfl
    (sortEvaluation P U s).map ((scalarTower P f g).inv.app M) =
      ModuleCat.ofHom (TensorRealization.scalarTower (k := R) (R := S) (S := U) (M := M.obj.carrier s)).symm.toLinearMap := rfl

/-- Setting 7.1: check the coefficient unit on the fixed tensor representative before applying faithful sort evaluation. -/
private theorem tensorUnitAtRepresentative {P Q : Presentation k} (i : Interpretation P Q)
    (R : CommAlgCat.{u} k) : (tensorRows k).UnitAt R i.arrow.op := by
  refine TheoryRows.rectangle_by_tests (p := (pullback i R).toCatHom)
    (q := (pullback i R).toCatHom) (scalarUnit Q R).hom.toCatHom₂
    (scalarUnit P R).hom.toCatHom₂ ((tensorRows k).square (𝟙 R) i.arrow.op)
    (show (pullback i R).toCatHom ≫ 𝟙 _ = 𝟙 _ ≫ (pullback i R).toCatHom by simp)
    (sortEvaluation P R) (sortEvaluation_ext (P := P) (R := R)) ?_
  intro M s
  exact (heq_of_eq (unitSortMap P R ((pullback i R).obj M) s)).trans
    (heq_of_eq ((pullSortMap i R ((scalarUnit Q R).hom.app M) s).trans
      (unitSortMap Q R M (i.program.onSort s)))).symm

/-- Setting 7.1: obtain naturality of the coefficient unit from its representative-level square. -/
theorem tensorUnitNatural (R : CommAlgCat.{u} k) : (tensorRows k).UnitNatural R := by
  intro X Y i
  exact Quotient.inductionOn (motive := fun a : Y.unop ⟶ X.unop => (tensorRows k).UnitAt R a.op)
    i.unop (fun j => tensorUnitAtRepresentative j R)

/-- Setting 7.1: check interchange of interpretation and two coefficient extensions on the original tensor representative. -/
private theorem tensorCompAtRepresentative {P Q : Presentation k} (i : Interpretation P Q)
    {R S U : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ U) :
    (tensorRows k).CompAt f g i.arrow.op := by
  refine TheoryRows.rectangle_by_tests (p := (pullback i R).toCatHom)
    (q := (pullback i U).toCatHom) (scalarTower Q f g).inv.toCatHom₂
    (scalarTower P f g).inv.toCatHom₂ ((tensorRows k).square (f ≫ g) i.arrow.op)
    ((tensorRows k).comp_square f g i.arrow.op) (sortEvaluation P U)
    (sortEvaluation_ext (P := P) (R := U)) ?_
  intro M s
  exact (heq_of_eq (towerInvSortMap P f g ((pullback i R).obj M) s)).trans
    (heq_of_eq ((pullSortMap i U ((scalarTower Q f g).inv.app M) s).trans
      (towerInvSortMap Q f g M (i.program.onSort s)))).symm

/-- Setting 7.1: faithful sort evaluation promotes the representative composition square to the natural coefficient comparison. -/
theorem tensorCompNatural {R S U : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ U) :
    (tensorRows k).CompNatural f g := by
  intro X Y i
  exact Quotient.inductionOn (motive := fun a : Y.unop ⟶ X.unop => (tensorRows k).CompAt f g a.op)
    i.unop (fun j => tensorCompAtRepresentative j f g)

/-- Both coherent actions with their actual transformations on the full Law subcategory.
In particular the scalar units and associators intertwine the entire partial value maps. -/
theorem bundled (k : Type u) [CommRing k] :
    ∃ F : CoefficientTheoryFamily (CommAlgCat.{u} k) (Presentation k),
      (∀ R P, F.fiber R P = Cat.of (Models P R)) ∧
      (∀ R {P Q} (i : Interpretation P Q), HEq (F.theoryPullback R i.arrow) (pullback i R)) ∧
      (∀ {R S} (f : R ⟶ S) P, HEq (F.coefficientChange f P) (coefficientChange P f)) ∧
      (∀ R P, HEq (F.theoryUnit R P) (eqToIso (theory_identity P R).symm)) ∧
      (∀ R {P Q W} (i : Interpretation P Q) (j : Interpretation Q W),
        HEq (F.theoryComposition R i.arrow j.arrow) (eqToIso (theory_composition i j R))) ∧
      (∀ R P, HEq (F.coefficientUnit R P) (scalarUnit P R)) ∧
      (∀ {R S T} (f : R ⟶ S) (g : S ⟶ T) P,
        HEq (F.coefficientComposition f g P) (scalarTower P f g)) ∧
      (∀ {R S} (f : R ⟶ S) {P Q} (i : Interpretation P Q),
        HEq (F.interchange f i.arrow) (eqToIso (coefficient_square i f))) := by
  refine ⟨(tensorRows k).assemble tensorUnitNatural tensorCompNatural, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intro R T
    exact heq_of_eq ((tensorRows k).readUnit tensorUnitNatural tensorCompNatural R T)
  · intro R X Y Z i j
    exact heq_of_eq ((tensorRows k).readComp tensorUnitNatural tensorCompNatural R i.arrow j.arrow)
  · intro R P
    exact heq_of_eq ((tensorRows k).readCoeffUnit tensorUnitNatural tensorCompNatural R P)
  · intro R S U f g P
    exact heq_of_eq ((tensorRows k).readCoeffComp tensorUnitNatural tensorCompNatural f g P)
  · intro R S f X Y i
    exact heq_of_eq ((tensorRows k).readInterchange tensorUnitNatural tensorCompNatural f i.arrow)

end SHIGURE.SemanticChanges.TensorTheory.Specified
