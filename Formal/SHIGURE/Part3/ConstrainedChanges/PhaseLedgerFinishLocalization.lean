import Formal.SHIGURE.Part3.ConstrainedChanges.PhaseLedgerFinishFiber
import Formal.SHIGURE.Part3.ConstrainedChanges.PhaseLedgerOldFixedLawOpen

/-! # Coefficient change and localized points of Example 8.15

## Implementation notes

The point comparison uses the existing affine candidate ring and its
localization. The two field values are read from the actual conditional
fiber. Inverting their product has exactly the universal property needed
for the chosen open subset, over all test algebras including the zero ring.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PhaseLedger

open CategoryTheory CategoryTheory.Limits

variable (R : Type u) [CommRing R]
variable {S : Type u} [CommRing S]

/-- Reconstruct the written rules after mapping their named coefficients.
The record component writes a new finish expression from the parameters.
The coefficient action with identity and composition is `finishAdmittedBaseChange`,
on the output groupoid whose records satisfy the written rule. -/
def finishRuleBaseChange (f : R →+* S) : RuleMap (finishRuleData R) (finishRuleData S) where
  onData
    | .coefficients => Parameters.map R f
    | .record => fun x => writeFinish S (Parameters.map R f x.parameters)
  onParameter
    | .coefficients => Parameters.map R f
    | .write => id
  domain_mem rule x := by
    cases rule with
    | coefficients => exact Set.mem_univ _
    | write =>
      let index : Fin (finishRuleShape.arity .write) := ⟨0, by
        change 0 < 1
        decide⟩
      have h : (writeFinish R (x.val.2 index)).Closed R := x.property
      apply (writeFinish_guard_iff S _).mpr
      simpa only [Parameters.map, map_mul, map_sub, map_zero, map_one] using
        congrArg f ((writeFinish_guard_iff R _).mp h)
  interpret_comm rule x := by cases rule <;> rfl

/-- The original syntax itself transports coefficientwise. -/
theorem finishExpression_baseChange (f : R →+* S) (p : Parameters R) :
    (finishRuleBaseChange R f).expression (finishExpression R p) =
      finishExpression S (Parameters.map R f p) := by
  apply congrArg (RuleExpr.app (R := finishRuleData S) .write PUnit.unit)
  funext i
  apply congrArg (RuleExpr.app (R := finishRuleData S) .coefficients (Parameters.map R f p))
  funext j
  exact j.elim0

variable {T : Type u} [CommRing T]

/-- Coefficient change on the admitted output groupoid of the written finish rules. -/
def finishAdmittedBaseChange (f : R →+* S) : FinishAdmitted R ⥤ FinishAdmitted S where
  obj x := FinishAdmitted.ofCandidate S (Candidate.map R f (x.toCandidate R))
  map g := eqToHom (congrArg
    (fun x : FinishAdmitted R => FinishAdmitted.ofCandidate S (Candidate.map R f (x.toCandidate R)))
    (finishAdmitted_eq_of_hom R g))
  map_id _ := ObjectProperty.hom_ext _ ((inferInstanceAs
    (Subsingleton (FinishComparison S _ _))).elim _ _)
  map_comp _ _ := ObjectProperty.hom_ext _ ((inferInstanceAs
    (Subsingleton (FinishComparison S _ _))).elim _ _)

/-- The coefficient functor realizes reconstruction on each admitted record. -/
theorem finishAdmittedBaseChange_record (f : R →+* S) (x : FinishAdmitted R) :
    ((finishAdmittedBaseChange R f).obj x).obj =
      (finishRuleBaseChange R f).onData .record x.obj := rfl

/-- When the original record is allowed, writing its coefficients over the
identity retains its originally supplied operation. -/
theorem finishRuleBaseChange_id_allowed (x : FinishRecord R) (hx : x.Allowed R) :
    (finishRuleBaseChange R (RingHom.id R)).onData .record x = x := by
  have h : Parameters.map R (RingHom.id R) x.parameters = x.parameters := by
    apply Parameters.ext <;> rfl
  change writeFinish R (Parameters.map R (RingHom.id R) x.parameters) = x
  rw [h]
  exact (FinishRecord.eq_written R x hx).symm

/-- Over the identity, reconstruction retains the original admitted record. -/
theorem finishAdmittedBaseChange_id :
    finishAdmittedBaseChange R (RingHom.id R) = 𝟭 (FinishAdmitted R) := by
  refine CategoryTheory.Functor.ext (fun x => ?_) (h_map := ?_)
  · apply ObjectProperty.FullSubcategory.ext
    exact (finishAdmittedBaseChange_record R (RingHom.id R) x).trans
      (finishRuleBaseChange_id_allowed R x.obj x.property)
  · intro x y g
    apply ObjectProperty.hom_ext (finishAdmissible R finishRuleShape.outputType)
    exact (inferInstanceAs (Subsingleton (FinishComparison R _ _))).elim _ _

/-- Coefficient change composes on admitted records and every comparison. -/
theorem finishAdmittedBaseChange_comp (f : R →+* S) (g : S →+* T) :
    finishAdmittedBaseChange R (g.comp f) =
      finishAdmittedBaseChange R f ⋙ finishAdmittedBaseChange S g := by
  refine CategoryTheory.Functor.ext (fun x => ?_) (h_map := ?_)
  · apply (finishAdmittedEquiv T).injective
    apply Subtype.ext
    apply Parameters.ext <;> rfl
  · intro x y h
    apply ObjectProperty.hom_ext (finishAdmissible T finishRuleShape.outputType)
    exact (inferInstanceAs (Subsingleton (FinishComparison T _ _))).elim _ _

/-- Transporting a synthesized closed rule's evaluation gives the evaluation
of the same written rule over the mapped coefficients. -/
theorem finishEvaluation_synthesized_baseChange (f : R →+* S) (p : Candidate R) :
    (finishAdmittedBaseChange R f).obj ((finishEvaluation R).obj (finishSyntaxOfCandidate R p)) =
      (finishEvaluation S).obj (finishSyntaxOfCandidate S (Candidate.map R f p)) := by
  apply ObjectProperty.FullSubcategory.ext
  rw [finishAdmittedBaseChange_record, finishEvaluation_synthesized, finishEvaluation_synthesized]
  all_goals rfl

/-- Transport the same named coordinates and the two units of an open-fiber point. -/
def UnitCandidate.map (f : R →+* S) (p : UnitCandidate R) : UnitCandidate S :=
  ⟨Candidate.map R f p.val, IsUnit.map f p.property.1, IsUnit.map f p.property.2⟩

/-- The original fixed-target groupoid transports by writing the mapped coefficients. -/
def finishEndpointBaseChange (f : R →+* S) : FinishEndpoint R ⥤ FinishEndpoint S where
  obj x := finishEndpointObj S ((finishAdmittedBaseChange R f).obj x.fst)
  map g := finishEndpointHom S
    (finishAdmitted_eq_of_hom S ((finishAdmittedBaseChange R f).map g.fst))
  map_id x := by
    apply CategoricalPullback.hom_ext
    · apply ObjectProperty.hom_ext (finishAdmissible S finishRuleShape.outputType)
      exact (inferInstanceAs (Subsingleton (FinishComparison S _ _))).elim _ _
    · exact Subsingleton.elim _ _
  map_comp f g := by
    apply CategoricalPullback.hom_ext
    · apply ObjectProperty.hom_ext (finishAdmissible S finishRuleShape.outputType)
      exact (inferInstanceAs (Subsingleton (FinishComparison S _ _))).elim _ _
    · exact Subsingleton.elim _ _

/-- Coefficient transport of the actual conditional fiber carries its unit witness. -/
def finishUnitBaseChange (f : R →+* S) : FinishUnitFiber R ⥤ FinishUnitFiber S where
  obj x := finishUnitObj S (UnitCandidate.map R f (finishUnitCandidate R x))
  map g := finishUnitHom S
    (finishAdmitted_eq_of_hom S ((finishAdmittedBaseChange R f).map g.fst.fst))
  map_id x := by
    apply CategoricalPullback.hom_ext
    · apply CategoricalPullback.hom_ext
      · apply ObjectProperty.hom_ext (finishAdmissible S finishRuleShape.outputType)
        exact (inferInstanceAs (Subsingleton (FinishComparison S _ _))).elim _ _
      · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _
  map_comp f g := by
    apply CategoricalPullback.hom_ext
    · apply CategoricalPullback.hom_ext
      · apply ObjectProperty.hom_ext (finishAdmissible S finishRuleShape.outputType)
        exact (inferInstanceAs (Subsingleton (FinishComparison S _ _))).elim _ _
      · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _

/-- Forgetting the open condition gives the same transported admitted output. -/
theorem finishUnitBaseChange_admitted (f : R →+* S) (x : FinishUnitFiber R) :
    ((finishUnitBaseChange R f).obj x).fst.fst =
      (finishAdmittedBaseChange R f).obj x.fst.fst := rfl

/-- The written finish primitive of a transported actual solution is the coefficientwise image
of the original primitive at every old ambient triple. -/
theorem finishUnit_baseChange_finish (f : R →+* S) (x : FinishUnitFiber R) (z : AmbientBusy R) :
    ((finishUnitBaseChange R f).obj x).fst.fst.obj.finishOp (f z.1, f z.2.1, f z.2.2) =
      (f (x.fst.fst.obj.finishOp z).1, f (x.fst.fst.obj.finishOp z).2) := by
  let p := (finishUnitCandidate R x).val.val
  have hx : x.fst.fst.obj.finishOp = finish R p := FinishAdmitted.finish_eq R x.fst.fst
  rw [hx]
  exact (coefficient_change_formulas R f p 0 z (0, 0)).2.2.1

/-- The Busy Law of the actual mapped record is carried by the same coefficient map. -/
theorem finishUnit_baseChange_busy (f : R →+* S) (x : FinishUnitFiber R) (z : AmbientBusy R) :
    ((finishUnitBaseChange R f).obj x).fst.fst.obj.residual S (f z.1, f z.2.1, f z.2.2) =
      f (x.fst.fst.obj.residual R z) := by
  let p := (finishUnitCandidate R x).val.val
  have hx : x.fst.fst.obj = writeFinish R p := FinishRecord.eq_written R _ x.fst.fst.property
  have hres : x.fst.fst.obj.residual R z = law R p z :=
    (congrArg (fun y => y.residual R z) hx).trans (writeFinish_residual R p z)
  change (writeFinish S (Parameters.map R f p)).residual S (f z.1, f z.2.1, f z.2.2) = _
  exact (writeFinish_residual S _ _).trans ((coefficient_change_formulas R f p 0 z (0, 0)).1.trans
    (congrArg f hres).symm)

variable (k : Type u) [CommRing k]

/-- The image of the product of the two evaluated coordinates in the original affine ring. -/
private abbrev evalDenominator : CandidateRing k :=
  Ideal.Quotient.mk _ (MvPolynomial.X 0 * MvPolynomial.X 1)

/-- The base ring acts through the candidate ring on the localization. -/
local instance unitCandidateAlgebra : Algebra k (UnitCandidateRing k) :=
  ((algebraMap (CandidateRing k) (UnitCandidateRing k)).comp (algebraMap k (CandidateRing k))).toAlgebra

/-- The base ring acts through the polynomial coefficients on the Laurent localization. -/
local instance torusAlgebra : Algebra k (TorusRing k) :=
  ((algebraMap (MvPolynomial (Fin 2) k) (TorusRing k)).comp
    (algebraMap k (MvPolynomial (Fin 2) k))).toAlgebra

variable [Algebra k R]

/-- Read the point furnished by the existing candidate-scheme theorem. -/
def finishAffinePointEquiv : (CandidateRing k →ₐ[k] R) ≃ Candidate R :=
  Classical.choose (candidate_scheme_points R k)

/-- The readout of the three original named affine coordinates. -/
theorem finishAffinePoint_coordinates (q : CandidateRing k →ₐ[k] R) :
    (finishAffinePointEquiv R k q).val.delta = q (Ideal.Quotient.mk _ (MvPolynomial.X 0)) ∧
    (finishAffinePointEquiv R k q).val.mu = q (Ideal.Quotient.mk _ (MvPolynomial.X 1)) ∧
    (finishAffinePointEquiv R k q).val.rho = q (Ideal.Quotient.mk _ (MvPolynomial.X 2)) :=
  Classical.choose_spec (candidate_scheme_points R k) q

/-- The affine point and coefficient change agree on each named coordinate. -/
theorem finishAffinePoint_natural [Algebra k S] (f : R →ₐ[k] S) (q : CandidateRing k →ₐ[k] R) :
    finishAffinePointEquiv S k (f.comp q) = Candidate.map R f.toRingHom (finishAffinePointEquiv R k q) := by
  apply Subtype.ext
  obtain ⟨hd, hm, hr⟩ := finishAffinePoint_coordinates R k q
  obtain ⟨hd', hm', hr'⟩ := finishAffinePoint_coordinates S k (f.comp q)
  exact Parameters.ext (hd'.trans (congrArg f hd.symm))
    (hm'.trans (congrArg f hm.symm)) (hr'.trans (congrArg f hr.symm))

/-- The affine point supplies the original written finish endpoint object. -/
def finishEndpointAffinePoint (q : CandidateRing k →ₐ[k] R) : FinishEndpoint R :=
  finishEndpointObj R (FinishAdmitted.ofCandidate R (finishAffinePointEquiv R k q))

/-- The affine point realizes the original endpoint object naturally over every coefficient map. -/
theorem finishEndpoint_affine_point_natural [Algebra k S] (f : R →ₐ[k] S)
    (q : CandidateRing k →ₐ[k] R) :
    (finishEndpointBaseChange R f.toRingHom).obj (finishEndpointAffinePoint R k q) =
      finishEndpointAffinePoint S k (f.comp q) :=
  congrArg (fun p => finishEndpointObj S (FinishAdmitted.ofCandidate S p))
    (finishAffinePoint_natural R k f q).symm

/-- The localization denominator is the product of the values actually selected in the fiber. -/
private theorem evalDenominator_eq (q : CandidateRing k →ₐ[k] R) :
    q (evalDenominator k) = (finishAffinePointEquiv R k q).val.delta * (finishAffinePointEquiv R k q).val.mu := by
  rw [show evalDenominator k = Ideal.Quotient.mk _ (MvPolynomial.X 0) *
    Ideal.Quotient.mk _ (MvPolynomial.X 1) from map_mul (Ideal.Quotient.mk _) _ _]
  rw [map_mul, (finishAffinePoint_coordinates R k q).1, (finishAffinePoint_coordinates R k q).2.1]

section LocalizationPoints

variable {K C L A : Type u} [CommRing K] [CommRing C] [CommRing L] [CommRing A]
  [Algebra K C] [Algebra C L] [Algebra K L] [Algebra K A]

/-- Restrict a point along the given localization map. -/
private def restrictLocalizationPoint
    (coefficients : ∀ a : K, algebraMap K L a = algebraMap C L (algebraMap K C a))
    (q : L →ₐ[K] A) : C →ₐ[K] A where
  toRingHom := q.toRingHom.comp (algebraMap C L)
  commutes' a := (congrArg q (coefficients a).symm).trans (q.commutes a)

/-- The localization universal property on algebra points, with its coefficient action fixed. -/
private def localizationPointEquiv (d : C) [IsLocalization.Away d L]
    (coefficients : ∀ a : K, algebraMap K L a = algebraMap C L (algebraMap K C a)) :
    (L →ₐ[K] A) ≃ {q : C →ₐ[K] A // IsUnit (q d)} := by
  let restrict (q : L →ₐ[K] A) := restrictLocalizationPoint coefficients q
  have unit (q : L →ₐ[K] A) : IsUnit (restrict q d) :=
    IsUnit.map q.toRingHom (IsLocalization.Away.algebraMap_isUnit (S := L) d)
  let extend (q : C →ₐ[K] A) (h : IsUnit (q d)) : L →ₐ[K] A :=
    { toRingHom := IsLocalization.Away.lift (S := L) (g := q.toRingHom) d h
      commutes' := fun a => by
        change (IsLocalization.Away.lift (S := L) (g := q.toRingHom) d h) (algebraMap K L a) =
          algebraMap K A a
        rw [coefficients a]
        exact (IsLocalization.Away.lift_eq (S := L) (g := q.toRingHom) d h
          (algebraMap K C a)).trans (q.commutes a) }
  have restrict_extend (q : C →ₐ[K] A) (h : IsUnit (q d)) :
      ((extend q h).toRingHom.comp (algebraMap C L)) = q.toRingHom :=
    IsLocalization.Away.lift_comp (S := L) (g := q.toRingHom) d h
  exact
    { toFun := fun q => ⟨restrict q, unit q⟩
      invFun := fun q => extend q.val q.property
      left_inv := fun q => AlgHom.coe_ringHom_injective
        (IsLocalization.ringHom_ext (Submonoid.powers d) (restrict_extend (restrict q) (unit q)))
      right_inv := fun q => Subtype.ext
        (AlgHom.coe_ringHom_injective (restrict_extend q.val q.property)) }

end LocalizationPoints

/-- Restriction along the actual localization map gives a candidate-ring point. -/
private def restrictUnitPoint (q : UnitCandidateRing k →ₐ[k] R) : CandidateRing k →ₐ[k] R :=
  restrictLocalizationPoint (fun _ => rfl) q

/-- Restriction and the universal extension for the distinguished open in the affine ring. -/
private def localizedPointEquiv : (UnitCandidateRing k →ₐ[k] R) ≃
    {q : CandidateRing k →ₐ[k] R // IsUnit (q (evalDenominator k))} :=
  localizationPointEquiv (L := UnitCandidateRing k) (evalDenominator k) (fun _ => rfl)

/-- The product condition on affine maps is exactly the two units in the conditional fiber. -/
private def unitAffineEquiv : {q : CandidateRing k →ₐ[k] R // IsUnit (q (evalDenominator k))} ≃
    UnitCandidate R where
  toFun q := ⟨finishAffinePointEquiv R k q.val,
    IsUnit.mul_iff.mp (evalDenominator_eq R k q.val ▸ q.property)⟩
  invFun p := by
    let a := (finishAffinePointEquiv R k).symm p.val
    refine ⟨a, ?_⟩
    rw [evalDenominator_eq, show finishAffinePointEquiv R k a = p.val from (finishAffinePointEquiv R k).apply_symm_apply _]
    exact p.property.1.mul p.property.2
  left_inv q := Subtype.ext ((finishAffinePointEquiv R k).symm_apply_apply q.val)
  right_inv p := Subtype.ext ((finishAffinePointEquiv R k).apply_symm_apply p.val)

/-- The localization represents exactly the two-unit coordinate condition of the actual fiber. -/
def finishUnitPointEquiv : (UnitCandidateRing k →ₐ[k] R) ≃ UnitCandidate R :=
  (localizedPointEquiv R k).trans (unitAffineEquiv R k)

private theorem finishUnitPoint_value (q : UnitCandidateRing k →ₐ[k] R) :
    (finishUnitPointEquiv R k q).val = finishAffinePointEquiv R k (restrictUnitPoint R k q) :=
  rfl

/-- The localized point readout is natural on all test algebras, with the original named inputs. -/
theorem finishUnitPoint_natural [Algebra k S] (f : R →ₐ[k] S) (q : UnitCandidateRing k →ₐ[k] R) :
    finishUnitPointEquiv S k (f.comp q) =
      UnitCandidate.map R f.toRingHom (finishUnitPointEquiv R k q) := by
  apply Subtype.ext
  have h : restrictUnitPoint S k (f.comp q) = f.comp (restrictUnitPoint R k q) :=
    AlgHom.ext fun _ => rfl
  calc
    _ = finishAffinePointEquiv S k (restrictUnitPoint S k (f.comp q)) := finishUnitPoint_value S k _
    _ = Candidate.map R f.toRingHom (finishAffinePointEquiv R k (restrictUnitPoint R k q)) :=
      (congrArg (finishAffinePointEquiv S k) h).trans (finishAffinePoint_natural R k f (restrictUnitPoint R k q))
    _ = _ := congrArg (Candidate.map R f.toRingHom) (finishUnitPoint_value R k q).symm

/-- A localized point and the actual conditional object transport to the same solution. -/
theorem finishUnitFiber_point_natural [Algebra k S] (f : R →ₐ[k] S)
    (q : UnitCandidateRing k →ₐ[k] R) :
    (finishUnitBaseChange R f.toRingHom).obj (finishUnitObj R (finishUnitPointEquiv R k q)) =
      finishUnitObj S (finishUnitPointEquiv S k (f.comp q)) :=
  congrArg (finishUnitObj S) (finishUnitPoint_natural R k f q).symm

/-- Candidate localization and the existing two-variable Laurent localization carry the same
base `k`-algebra structure by the named coefficient calculation. -/
def finishUnitTorusAlgEquiv : UnitCandidateRing k ≃ₐ[k] TorusRing k :=
  let e := Classical.choose (unit_candidate_ring_iso k)
  AlgEquiv.ofRingEquiv (f := e) (Classical.choose_spec (unit_candidate_ring_iso k)).1

/-- The actual conditional groupoid is the discrete groupoid of the localized candidate points. -/
theorem finishUnitFiber_localized_points :
    Nonempty (Discrete (UnitCandidateRing k →ₐ[k] R) ≌ FinishUnitFiber R) := by
  letI := finishUnitCandidates_isEquivalence R
  exact ⟨(Discrete.equivalence (finishUnitPointEquiv R k)).trans
    (finishUnitCandidates R).asEquivalence.symm⟩

/-- The actual conditional groupoid is the torus on all coefficient algebras. -/
theorem finishUnitFiber_torus_points :
    Nonempty (Discrete (TorusRing k →ₐ[k] R) ≌ FinishUnitFiber R) := by
  let e := finishUnitTorusAlgEquiv k
  let points : (TorusRing k →ₐ[k] R) ≃ (UnitCandidateRing k →ₐ[k] R) :=
    { toFun := fun f => f.comp e.toAlgHom
      invFun := fun f => f.comp e.symm.toAlgHom
      left_inv := fun f => AlgHom.ext fun z => congrArg f (e.apply_symm_apply z)
      right_inv := fun f => AlgHom.ext fun z => congrArg f (e.symm_apply_apply z) }
  obtain ⟨h⟩ := finishUnitFiber_localized_points R k
  exact ⟨(Discrete.equivalence points).trans h⟩

/-- Retaining the actual written inputs prevents identification of the two degenerate finish records. -/
theorem degenerate_finish_named_comparison_empty [Nontrivial R] (delta : R) :
    (∀ z, (writeFinish R ⟨delta, 0, 0⟩).finishOp z =
      (writeFinish R ⟨delta, 0, 1⟩).finishOp z) ∧
    IsEmpty (writeFinish R ⟨delta, 0, 0⟩ ⟶ writeFinish R ⟨delta, 0, 1⟩) := by
  refine ⟨fun z => mu_zero_finish_independent R delta 0 1 z, ⟨fun f => ?_⟩⟩
  exact named_parameters_distinct R delta (congrArg FinishRecord.parameters
    (FinishComparison.record_eq R f))

end SHIGURE.ConstrainedChanges.PhaseLedger
