import Formal.SHIGURE.Part3.SemanticChanges.NativeSetLiteralTotalComparisons

/-! # Whole literal fixed Hom in the actual Set change groupoid

An actual comparison of literal total changes comes from a literal fixed
comparison exactly when the two theory isomorphisms are identities and the
two decoded state isomorphisms fix the original designated carriers. The
state equation is read from the actual total square.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetTotalConsumers

open CategoryTheory
open LiteralMixed

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- When the theory isomorphism is the identity, cancel the pullback unit to decode a state
comparison in Theorem 7.6. -/
private def removeIdentityState {R : Theory.{u}} {A B : Model R} (α : R ≅ R)
    (identity : α = Iso.refl R) (a : A ≅ (Theory.modelPullback α.hom).obj B) : A ≅ B := by
  subst α
  exact a ≪≫ (primitiveIdentityStateIso R B).symm

/-- Cancellation of the identity pullback unit recovers an inserted endpoint isomorphism in Theorem
7.6. -/
private theorem removeIdentityState_recover {R : Theory.{u}} {A B : Model R} (a : A ≅ B)
    (identity : Iso.refl R = Iso.refl R) :
    removeIdentityState (Iso.refl R) identity (a ≪≫ primitiveIdentityStateIso R B) = a := by
  change (a ≪≫ primitiveIdentityStateIso R B) ≪≫ (primitiveIdentityStateIso R B).symm = a
  rw [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- In Theorem 7.6 the inverse law forces the inverse model map to fix every shared carrier fixed by
the forward map. -/
private theorem fixedInverse_fixes {T : Theory.{u}} {names : Subsignature K T.signature} {D : Structure K}
    {A B : FixedModel T names D} (a : A.model ≅ B.model)
    (fixed : FixedModel.FixesCarriers A B a.hom) : FixedModel.FixesCarriers B A a.inv := by
  intro k x
  have point := congrArg (fun g : B.model ⟶ B.model => g.hom.onSort (names.val.onSort k) x) a.inv_hom_id
  change (a.inv ≫ a.hom).hom.onSort (names.val.onSort k) x = x at point
  rw [Model.comp_apply] at point
  rw [fixed k] at point
  have h := congrArg (cast ((B.carrier_eq k).trans (A.carrier_eq k).symm)) point
  simpa only [cast_cast, cast_eq] using h

/-- Lift an endpoint isomorphism for Theorem 7.6 using its forward fixed-carrier condition and the
inverse law. -/
private def restoreFixedIso {T : Theory.{u}} {names : Subsignature K T.signature} {D : Structure K}
    {A B : FixedModel T names D} (a : A.model ≅ B.model)
    (fixed : FixedModel.FixesCarriers A B a.hom) : A ≅ B where
  hom := FixedModel.Hom.mk a.hom fixed
  inv := FixedModel.Hom.mk a.inv (fixedInverse_fixes a fixed)
  hom_inv_id := FixedModel.Hom.ext a.hom_inv_id
  inv_hom_id := FixedModel.Hom.ext a.inv_hom_id

/-- For Theorem 7.6, forgetting the lift of a carrier-fixing isomorphism recovers the model
comparison used in the square. -/
private theorem restoreFixedIso_forget {T : Theory.{u}} {names : Subsignature K T.signature} {D : Structure K}
    {A B : FixedModel T names D} (a : A.model ≅ B.model)
    (fixed : FixedModel.FixesCarriers A B a.hom) :
    FixedModel.forget.mapIso (restoreFixedIso a fixed) = a := by
  apply Iso.ext
  rfl

/-- Fixed-map extensionality recovers the original endpoint isomorphism after forgetting and
restoring its fixed data in Theorem 7.6. -/
private theorem restoreFixedIso_recover {T : Theory.{u}} {names : Subsignature K T.signature} {D : Structure K}
    {A B : FixedModel T names D} (a : A ≅ B)
    (fixed : FixedModel.FixesCarriers A B (FixedModel.forget.mapIso a).hom) :
    restoreFixedIso (FixedModel.forget.mapIso a) fixed = a := by
  apply Iso.ext
  apply FixedModel.Hom.ext
  rfl

/-- In Theorem 7.6, equality with a forgotten endpoint comparison identifies the lift independently
of the proof of carrier fixation. -/
private theorem restoreFixedIso_of_eq {T : Theory.{u}} {names : Subsignature K T.signature} {D : Structure K}
    {A B : FixedModel T names D} (a : A.model ≅ B.model) (e : A ≅ B)
    (fixed : FixedModel.FixesCarriers A B a.hom) (same : a = FixedModel.forget.mapIso e) :
    restoreFixedIso a fixed = e := by
  subst a
  exact restoreFixedIso_recover e fixed

/-- Read the independent actual four components from a total comparison. -/
abbrev literalTotalReadback (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D}
    (g : (literalTotal f D C).toCore ⟶ (literalTotal f D C').toCore) :
    SetTotalComparison (literalTotal f D C).comparison (literalTotal f D C').comparison :=
  (setTotalComparisonChangeHomEquiv _ _).symm g

/-- An actual total comparison fixes the literal context when both theory
isos are identities and the two original carrier maps fix the designated
source and target carriers. The actual comparison already contains its κ equation. -/
structure IsLiteralFixedComparison (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D}
    (g : (literalTotal f D C).toCore ⟶ (literalTotal f D C').toCore) : Prop where
  sourceIdentity : (literalTotalReadback f D g).val.1 = Iso.refl P.theory
  targetIdentity : (literalTotalReadback f D g).val.2.1 = Iso.refl Q.theory
  fixesSource : FixedModel.FixesCarriers (readSource f D C) (readSource f D C')
    (removeIdentityState _ sourceIdentity (literalTotalReadback f D g).val.2.2.1).hom
  fixesTarget : FixedModel.FixesCarriers (readTarget f D C) (readTarget f D C')
    (removeIdentityState _ targetIdentity (literalTotalReadback f D g).val.2.2.2).hom

/-- Given the inserted four components in Theorem 7.6, cancel the source pullback unit to recover
the source isomorphism. -/
private theorem removeSourceState_of_eq {S T : Theory.{u}} {A A' : Model S} {B B' : Model T}
    (d : SetTotalComparisonData (TotalModel.ofModel S A) (TotalModel.ofModel T B)
      (TotalModel.ofModel S A') (TotalModel.ofModel T B'))
    (identity : d.1 = Iso.refl S) (a : A ≅ A') (b : B ≅ B')
    (same : d = ⟨Iso.refl S, Iso.refl T,
      a ≪≫ primitiveIdentityStateIso S A', b ≪≫ primitiveIdentityStateIso T B'⟩) :
    removeIdentityState _ identity d.2.2.1 = a := by
  subst d
  exact removeIdentityState_recover a identity

/-- Given the inserted four components in Theorem 7.6, cancel the target pullback unit to recover
the target isomorphism. -/
private theorem removeTargetState_of_eq {S T : Theory.{u}} {A A' : Model S} {B B' : Model T}
    (d : SetTotalComparisonData (TotalModel.ofModel S A) (TotalModel.ofModel T B)
      (TotalModel.ofModel S A') (TotalModel.ofModel T B'))
    (identity : d.2.1 = Iso.refl T) (a : A ≅ A') (b : B ≅ B')
    (same : d = ⟨Iso.refl S, Iso.refl T,
      a ≪≫ primitiveIdentityStateIso S A', b ≪≫ primitiveIdentityStateIso T B'⟩) :
    removeIdentityState _ identity d.2.2.2 = b := by
  subst d
  exact removeIdentityState_recover b identity

/-- For a literal mixed isomorphism in Theorem 7.6, expose both theory identities and endpoint units
to check the fixed conditions. -/
private theorem literalMappedData (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D} (e : C ≅ C') :
    (literalTotalReadback f D (literalTotalComparison f D e)).val =
      ⟨Iso.refl P.theory, Iso.refl Q.theory,
        FixedModel.forget.mapIso (readSourceIso f D e) ≪≫
          primitiveIdentityStateIso P.theory (readSource f D C').model,
        FixedModel.forget.mapIso (readTargetIso f D e) ≪≫
          primitiveIdentityStateIso Q.theory (readTarget f D C').model⟩ :=
  (congrArg Subtype.val (literalTotalComparison_readback f D e)).trans
    (literalTotalRawComparison_data f D e)

/-- Mapping a literal mixed comparison fixes both original shared carrier families. -/
theorem literalTotalComparison_isFixed (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D} (e : C ≅ C') :
    IsLiteralFixedComparison f D (literalTotalComparison f D e) := by
  have data := literalMappedData f D e
  refine ⟨congrArg Sigma.fst data, congrArg (fun d => d.2.1) data, ?_, ?_⟩
  · rw [removeSourceState_of_eq _ _ _ _ data]
    exact FixedModel.Hom.fixes (readSourceIso f D e).hom
  · rw [removeTargetState_of_eq _ _ _ _ data]
    exact FixedModel.Hom.fixes (readTargetIso f D e).hom

/-- The decoded independent source comparison with its actual fixed-carrier condition. -/
def literalTotalReadSource (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D}
    {g : (literalTotal f D C).toCore ⟶ (literalTotal f D C').toCore}
    (fixed : IsLiteralFixedComparison f D g) :
    readSource f D C ≅ readSource f D C' :=
  restoreFixedIso (removeIdentityState _ fixed.sourceIdentity
    (literalTotalReadback f D g).val.2.2.1) fixed.fixesSource

/-- The decoded independent target comparison with its actual fixed-carrier condition. -/
def literalTotalReadTarget (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D}
    {g : (literalTotal f D C).toCore ⟶ (literalTotal f D C').toCore}
    (fixed : IsLiteralFixedComparison f D g) :
    readTarget f D C ≅ readTarget f D C' :=
  restoreFixedIso (removeIdentityState _ fixed.targetIdentity
    (literalTotalReadback f D g).val.2.2.2) fixed.fixesTarget

/-- With both theory components equal to identities, reinserting the pullback units reconstructs the
dependent comparison tuple in Theorem 7.6. -/
private theorem reinsertData {S T : Theory.{u}} {A A' : Model S} {B B' : Model T}
    (d : SetTotalComparisonData (TotalModel.ofModel S A) (TotalModel.ofModel T B)
      (TotalModel.ofModel S A') (TotalModel.ofModel T B'))
    (source : d.1 = Iso.refl S) (target : d.2.1 = Iso.refl T) :
    (⟨Iso.refl S, Iso.refl T,
      removeIdentityState _ source d.2.2.1 ≪≫ primitiveIdentityStateIso S A',
      removeIdentityState _ target d.2.2.2 ≪≫ primitiveIdentityStateIso T B'⟩ :
        SetTotalComparisonData (TotalModel.ofModel S A) (TotalModel.ofModel T B)
          (TotalModel.ofModel S A') (TotalModel.ofModel T B')) = d := by
  rcases d with ⟨α, β, a, b⟩
  change α = Iso.refl S at source
  change β = Iso.refl T at target
  subst α
  subst β
  change (⟨Iso.refl S, Iso.refl T,
      (a ≪≫ (primitiveIdentityStateIso S A').symm) ≪≫ primitiveIdentityStateIso S A',
      (b ≪≫ (primitiveIdentityStateIso T B').symm) ≪≫ primitiveIdentityStateIso T B'⟩ :
        SetTotalComparisonData (TotalModel.ofModel S A) (TotalModel.ofModel T B)
          (TotalModel.ofModel S A') (TotalModel.ofModel T B')) = _
  simp only [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]

/-- The literal fixed conditions in Theorem 7.6 let the two decoded endpoint lifts recover all four
components of the total comparison. -/
private theorem literalDecodedData (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D}
    {g : (literalTotal f D C).toCore ⟶ (literalTotal f D C').toCore}
    (fixed : IsLiteralFixedComparison f D g) :
    fixedPrimitiveEndpointData (literalPrimitive f D C) (literalPrimitive f D C')
      (FixedModel.forget.mapIso (literalTotalReadSource f D fixed))
      (FixedModel.forget.mapIso (literalTotalReadTarget f D fixed)) =
        (literalTotalReadback f D g).val := by
  unfold fixedPrimitiveEndpointData literalTotalReadSource literalTotalReadTarget
  rw [restoreFixedIso_forget, restoreFixedIso_forget]
  exact reinsertData _ fixed.sourceIdentity fixed.targetIdentity

/-- The actual κ equation supplies the original whole FixedHom square. -/
def literalEndpointPairOfTotal (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D}
    {g : (literalTotal f D C).toCore ⟶ (literalTotal f D C').toCore}
    (fixed : IsLiteralFixedComparison f D g) : EndpointIsoPair f D C C' := by
  let a := literalTotalReadSource f D fixed
  let b := literalTotalReadTarget f D fixed
  refine ⟨(a, b), (literalPrimitive_square_iff f D a b).2 ?_⟩
  apply (fixedPrimitiveEndpointData_square_iff (literalPrimitive f D C) (literalPrimitive f D C')
    (FixedModel.forget.mapIso a) (FixedModel.forget.mapIso b)).1
  rw [literalDecodedData f D fixed]
  exact (literalTotalReadback f D g).property

/-- Inverse readback reconstructs the entire mixed comparison from the actual total Hom. -/
def literalComparisonOfTotal (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D}
    {g : (literalTotal f D C).toCore ⟶ (literalTotal f D C').toCore}
    (fixed : IsLiteralFixedComparison f D g) : C ≅ C' :=
  assembleEndpointIsoPair f D (literalEndpointPairOfTotal f D fixed)

/-- At the one original shared sort the comparison decoded from the actual total Hom is the prescribed identity. -/
theorem literalComparisonOfTotal_shared (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D}
    {g : (literalTotal f D C).toCore ⟶ (literalTotal f D C').toCore}
    (fixed : IsLiteralFixedComparison f D g) (k : K.SortType)
    (x : C.model.obj.carrier (sharedSort P Q k)) :
    (FixedModel.Hom.modelHom (literalComparisonOfTotal f D fixed).hom).hom.onSort
        (sharedSort P Q k) x =
      cast ((C.carrier_eq k).trans (C'.carrier_eq k).symm) x :=
  FixedModel.Hom.fixes (literalComparisonOfTotal f D fixed).hom k x

/-- Decoding and re-evaluating an arbitrary admissible actual total Hom recovers its whole comparison. -/
theorem literalTotalComparison_ofTotal (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D}
    {g : (literalTotal f D C).toCore ⟶ (literalTotal f D C').toCore}
    (fixed : IsLiteralFixedComparison f D g) :
    literalTotalComparison f D (literalComparisonOfTotal f D fixed) = g := by
  apply (setTotalComparisonChangeHomEquiv _ _).symm.injective
  rw [literalTotalComparison_readback]
  apply Subtype.ext
  rw [literalTotalRawComparison_data, literalComparisonOfTotal,
    readSourceIso_assembleEndpointIsoPair, readTargetIso_assembleEndpointIsoPair]
  exact literalDecodedData f D fixed

/-- The whole original mixed Hom, including its inverse, survives actual total evaluation and readback. -/
theorem literalComparisonOfTotal_toTotal (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D} (e : C ≅ C') :
    literalComparisonOfTotal f D (literalTotalComparison_isFixed f D e) = e := by
  apply (endpointIsoPairEquiv f D C C').injective
  change readEndpointIsoPair f D
    (assembleEndpointIsoPair f D (literalEndpointPairOfTotal f D
      (literalTotalComparison_isFixed f D e))) = _
  rw [readEndpointIsoPair_assembleEndpointIsoPair]
  apply Subtype.ext
  apply Prod.ext
  · change literalTotalReadSource f D (literalTotalComparison_isFixed f D e) = readSourceIso f D e
    unfold literalTotalReadSource
    exact restoreFixedIso_of_eq _ _ _
      (removeSourceState_of_eq _ _ _ _ (literalMappedData f D e))
  · change literalTotalReadTarget f D (literalTotalComparison_isFixed f D e) = readTargetIso f D e
    unfold literalTotalReadTarget
    exact restoreFixedIso_of_eq _ _ _
      (removeTargetState_of_eq _ _ _ _ (literalMappedData f D e))

/-- The whole fixed Hom is exactly the actual total Hom cut out by the
identity theory components and the two original designated-carrier identities. -/
def literalTotalFixedHomEquiv (f : P ⟶ Q) (D : Structure K)
    (C C' : ComparisonFixedModel f D) :
    (C ≅ C') ≃ {g : (literalTotal f D C).toCore ⟶ (literalTotal f D C').toCore //
      IsLiteralFixedComparison f D g} where
  toFun e := ⟨literalTotalComparison f D e, literalTotalComparison_isFixed f D e⟩
  invFun g := literalComparisonOfTotal f D g.property
  left_inv := literalComparisonOfTotal_toTotal f D
  right_inv g := Subtype.ext (literalTotalComparison_ofTotal f D g.property)

end SHIGURE.SemanticChanges.NativeSetTotalConsumers
