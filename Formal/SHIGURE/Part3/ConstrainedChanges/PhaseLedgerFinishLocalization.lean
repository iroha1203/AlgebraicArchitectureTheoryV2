import Formal.SHIGURE.Part3.ConstrainedChanges.PhaseLedgerFinishFiber
import Formal.SHIGURE.Part3.ConstrainedChanges.PhaseLedgerOldFixedLawOpen
import Formal.SHIGURE.Part3.ConstrainedChanges.RuleTransport

/-! # Coefficient change and localized points of Example 8.15

## Implementation notes

The point comparison uses the existing affine candidate ring and its
localization. The two evaluated coordinates are read from the actual conditional
fiber. Inverting their product has exactly the universal property needed
for the chosen open subset, over all test algebras including the zero ring.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PhaseLedger

open CategoryTheory CategoryTheory.Limits

variable (R : Type u) [CommRing R]
variable {S : Type u} [CommRing S]

variable {T : Type u} [CommRing T]

/-- Both coordinate expressions and every named parameter are mapped coefficientwise. -/
def FinishRecord.map (f : R →+* S) (x : FinishRecord R) : FinishRecord S :=
  ⟨Parameters.map R f x.parameters, fun j => MvPolynomial.map f (x.finishPolynomial j)⟩

/-- Mapping the raw coordinate polynomials and named parameters along the identity
simplifies to the original record. -/
@[simp] theorem FinishRecord.map_id (x : FinishRecord R) : x.map R (RingHom.id R) = x := by
  apply FinishRecord.ext
  · exact Parameters.ext rfl rfl rfl
  · funext j
    exact MvPolynomial.map_id _

/-- Simplify two successive coefficient maps on the coordinate polynomials and
named parameters to a single map along the composite. -/
@[simp] theorem FinishRecord.map_comp (f : R →+* S) (g : S →+* T) (x : FinishRecord R) :
    (x.map R f).map S g = x.map R (g.comp f) := by
  apply FinishRecord.ext
  · rfl
  · funext j
    exact MvPolynomial.map_map f g _

/-- The coefficient map preserves the evaluation of both raw coordinates. -/
theorem FinishRecord.finishOp_map (f : R →+* S) (x : FinishRecord R) (z : AmbientBusy R) :
    (x.map R f).finishOp (f z.1, f z.2.1, f z.2.2) =
      (f (x.finishOp z).1, f (x.finishOp z).2) := by
  have inputs : (f ∘ (![z.1, z.2.1, z.2.2] : Fin 3 → R)) =
      (![f z.1, f z.2.1, f z.2.2] : Fin 3 → S) := by
    funext i
    fin_cases i <;> rfl
  apply Prod.ext
  all_goals
    simp only [FinishRecord.finishOp, FinishRecord.map, MvPolynomial.eval₂_map,
      MvPolynomial.eval₂_comp_left, RingHom.id_comp, RingHom.comp_id, inputs]

/-- The original written rule itself is mapped by the raw coefficient action. -/
@[simp] theorem writeFinish_map (f : R →+* S) (p : Parameters R) :
    (writeFinish R p).map R f = writeFinish S (Parameters.map R f p) := by
  apply FinishRecord.ext
  · rfl
  funext j
  fin_cases j <;> simp [FinishRecord.map, writeFinish, Parameters.map]

/-- The raw output groupoid transports every written coordinate and every comparison. -/
def finishRawBaseChange (f : R →+* S) : FinishRecord R ⥤ FinishRecord S where
  obj x := x.map R f
  map g := FinishComparison.ofEq S (congrArg (FinishRecord.map R f) (g.record_eq R))
  map_id _ := (inferInstanceAs (Subsingleton (FinishComparison S _ _))).elim _ _
  map_comp _ _ := (inferInstanceAs (Subsingleton (FinishComparison S _ _))).elim _ _

/-- The identity coefficient map induces the identity functor on all raw records
and their actual fixed-coordinate comparisons. -/
theorem finishRawBaseChange_id : finishRawBaseChange R (RingHom.id R) = 𝟭 (FinishRecord R) :=
  CategoryTheory.Functor.ext (FinishRecord.map_id R)
    (h_map := fun _ _ _ => (inferInstanceAs (Subsingleton (FinishComparison R _ _))).elim _ _)

/-- The composite coefficient map induces the composite functor on raw records
and on every actual fixed-coordinate comparison. -/
theorem finishRawBaseChange_comp (f : R →+* S) (g : S →+* T) :
    finishRawBaseChange R (g.comp f) = finishRawBaseChange R f ⋙ finishRawBaseChange S g :=
  CategoryTheory.Functor.ext (fun x => (FinishRecord.map_comp R f g x).symm)
    (h_map := fun _ _ _ => (inferInstanceAs (Subsingleton (FinishComparison T _ _))).elim _ _)

/-- Zero finish is an actual raw input even though it fails the written finish test.
Over the identity it retains the two zero output polynomials. -/
theorem zeroFinish_raw_id_and_rejected :
    let x : FinishRecord ℚ := ⟨⟨0, 0, 1⟩, fun _ => 0⟩
    (finishRawBaseChange ℚ (RingHom.id ℚ)).obj x = x ∧ ¬ x.Allowed ℚ := by
  dsimp only
  refine ⟨FinishRecord.map_id ℚ _, fun h => ?_⟩
  have eq := congrArg (fun y : FinishRecord ℚ => y.finishOp (1, 0, 0))
    (FinishRecord.eq_written ℚ _ h)
  change (⟨⟨0, 0, 1⟩, fun _ => 0⟩ : FinishRecord ℚ).finishOp (1, 0, 0) =
    (writeFinish ℚ ⟨0, 0, 1⟩).finishOp (1, 0, 0) at eq
  rw [writeFinish_finishOp] at eq
  norm_num [FinishRecord.finishOp, finish] at eq

/-- The primitive rule transport acts by the same raw coefficient map.
The domain proof transports the original closure guard. -/
def finishRuleBaseChange (f : R →+* S) : RuleMap (finishRuleData R) (finishRuleData S) where
  onData
    | .coefficients => Parameters.map R f
    | .record => FinishRecord.map R f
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
  interpret_comm rule x := by
    cases rule
    · rfl
    · exact writeFinish_map R f _

/-- The original syntax itself transports coefficientwise. -/
theorem finishExpression_baseChange (f : R →+* S) (p : Parameters R) :
    (finishRuleBaseChange R f).expression (finishExpression R p) =
      finishExpression S (Parameters.map R f p) := by
  apply congrArg (RuleExpr.app (R := finishRuleData S) .write PUnit.unit)
  funext i
  apply congrArg (RuleExpr.app (R := finishRuleData S) .coefficients (Parameters.map R f p))
  funext j
  exact j.elim0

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

/-- Restricting the raw transport preserves exactly the existing admitted records. -/
theorem finishRawBaseChange_allowed (f : R →+* S) (x : FinishRecord R) (hx : x.Allowed R) :
    ((finishRawBaseChange R f).obj x).Allowed S := by
  have written := FinishRecord.eq_written R x hx
  have h : (x.map R f) = writeFinish S (Parameters.map R f x.parameters) := by
    rw [written, writeFinish_map]
    rfl
  have closed : (writeFinish R x.parameters).Closed R := written ▸ hx.2
  change (x.map R f).Allowed S
  rw [h]
  refine ⟨rfl, (writeFinish_guard_iff S _).mpr ?_⟩
  simpa only [Parameters.map, map_mul, map_sub, map_zero, map_one] using
    congrArg f ((writeFinish_guard_iff R _).mp closed)

/-- On admitted records the actual candidate action agrees with the raw transport. -/
theorem finishAdmittedBaseChange_record (f : R →+* S) (x : FinishAdmitted R) :
    ((finishAdmittedBaseChange R f).obj x).obj =
      (finishRuleBaseChange R f).onData .record x.obj := by
  change writeFinish S (Parameters.map R f x.obj.parameters) = x.obj.map R f
  rw [FinishRecord.eq_written R x.obj x.property, writeFinish_map]
  all_goals rfl

/-- The rule map over the identity retains both output polynomials and all named parameters
of every raw record. -/
theorem finishRuleBaseChange_id (x : FinishRecord R) :
    (finishRuleBaseChange R (RingHom.id R)).onData .record x = x :=
  FinishRecord.map_id R x

/-- Over the identity, reconstruction retains the original admitted record. -/
theorem finishAdmittedBaseChange_id :
    finishAdmittedBaseChange R (RingHom.id R) = 𝟭 (FinishAdmitted R) := by
  refine CategoryTheory.Functor.ext (fun x => ?_) (h_map := ?_)
  · apply ObjectProperty.FullSubcategory.ext
    exact (finishAdmittedBaseChange_record R (RingHom.id R) x).trans
      (finishRuleBaseChange_id R x.obj)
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
  exact writeFinish_map R f p.val

/-- Coefficient change sends each actual generator to its raw comparison,
with endpoints identified by recursive evaluation of the mapped expressions. -/
def finishComparisonBaseChange (f : R →+* S) :
    RuleComparisonMap (finishRuleBaseChange R f) (finishPresentation R).graph
      (finishPresentation S).graph where
  onGenerator {x y} e := by
    let transport := finishRuleBaseChange R f
    exact eqToHom (transport.eval_candidate x) ≫ (finishRawBaseChange R f).map e ≫
      eqToHom (transport.eval_candidate y).symm

/-- The original relations identify every pair of parallel comparison words. -/
theorem finishBaseChange_relations (f : R →+* S) :
    PreservesRuleRelations (finishPresentation R) (finishPresentation S)
      (finishComparisonBaseChange R f) := by
  intro x y a b _
  exact CategoryTheory.Quotient.sound _ trivial

/-- Transport actual closed syntax and all its comparisons through the original quotient. -/
def finishSyntaxBaseChange (f : R →+* S) :
    SyntaxGroupoid (finishPresentation R) ⥤ SyntaxGroupoid (finishPresentation S) :=
  syntaxTransport (finishPresentation R) (finishPresentation S)
    (finishComparisonBaseChange R f) (finishBaseChange_relations R f)

/-- For any ring map, uniqueness of comparisons fixing the frame in Example 8.15 gives the generator
compatibility of Proposition 8.2. -/
private theorem finishBaseChange_generatorSound (f : R →+* S) :
    GeneratorTransportSound (finishComparisonBaseChange R f) (finishRawBaseChange R f)
      (fun _ => rfl) := by
  intro x y a
  exact (inferInstanceAs (Subsingleton (FinishComparison S _ _))).elim _ _

/-- Restriction of the raw action is the same coefficient functor used by the fibers. -/
theorem finishAdmittedBaseChange_eq_restrict (f : R →+* S) :
    finishAdmittedBaseChange R f =
      admissibleTransport (finishAdmissible R) (finishAdmissible S)
        (finishRawBaseChange R f) (finishRawBaseChange_allowed R f) := by
  refine CategoryTheory.Functor.ext (fun x => ?_) (h_map := ?_)
  · apply ObjectProperty.FullSubcategory.ext
    exact finishAdmittedBaseChange_record R f x
  · intro x y a
    apply ObjectProperty.hom_ext (finishAdmissible S finishRuleShape.outputType)
    exact (inferInstanceAs (Subsingleton (FinishComparison S _ _))).elim _ _

/-- The original evaluation functor commutes with coefficient change on every comparison word. -/
def finishEvaluationBaseChangeIso (f : R →+* S) :
    finishEvaluation R ⋙ finishAdmittedBaseChange R f ≅
      finishSyntaxBaseChange R f ⋙ finishEvaluation S := by
  rw [finishAdmittedBaseChange_eq_restrict]
  exact evaluationTransportIso (finishPresentation R) (finishPresentation S)
    (finishAdmissible R) (finishAdmissible S)
    (finish_locallySound R) (finish_locallySound S)
    (finish_relationsSound R) (finish_relationsSound S)
    (finishComparisonBaseChange R f) (finishBaseChange_relations R f)
    (finishRawBaseChange R f) (fun _ => rfl) (finishRawBaseChange_allowed R f)
    (finishBaseChange_generatorSound R f)

/-- The relations chosen for the finish syntax of Example 8.15 identify all parallel words,
simplifying transport of comparisons in Definition 8.1. -/
private theorem finishSyntaxHomSubsingleton (x y : SyntaxGroupoid (finishPresentation R)) :
    Subsingleton (x ⟶ y) := by
  constructor
  intro f g
  refine Quot.inductionOn f (fun p => Quot.inductionOn g (fun q => ?_))
  exact CategoryTheory.Quotient.sound _ (show True from trivial)

/-- Induct on finish expressions to extend the identity action on the three named coefficients of
Example 8.15 to all candidates. -/
private theorem finishExpr_map_id {i : FinishKind} (x : RuleExpr (finishRuleData R) i) :
    (finishRuleBaseChange R (RingHom.id R)).expression x = x := by
  refine @RuleExpr.rec finishRuleShape (finishRuleData R)
    (fun _ expr => (finishRuleBaseChange R (RingHom.id R)).expression expr = expr) ?_ i x
  intro rule p args ih
  cases rule
  · have param : Parameters.map R (RingHom.id R) p = p :=
      Parameters.ext rfl rfl rfl
    change RuleExpr.app (R := finishRuleData R) .coefficients
      (Parameters.map R (RingHom.id R) p) _ = _
    rw [param]
    exact congrArg (RuleExpr.app (R := finishRuleData R) FinishSymbol.coefficients p) (funext ih)
  · exact congrArg (RuleExpr.app (R := finishRuleData R) FinishSymbol.write p) (funext ih)

/-- For two ring maps, propagate composition on the parameter triple through each rule of Example
8.15 to compare candidate transports. -/
private theorem finishExpr_map_comp (f : R →+* S) (g : S →+* T)
    {i : FinishKind} (x : RuleExpr (finishRuleData R) i) :
    (finishRuleBaseChange R (g.comp f)).expression x =
      (finishRuleBaseChange S g).expression ((finishRuleBaseChange R f).expression x) := by
  refine @RuleExpr.rec finishRuleShape (finishRuleData R)
    (fun _ expr => (finishRuleBaseChange R (g.comp f)).expression expr =
      (finishRuleBaseChange S g).expression
        ((finishRuleBaseChange R f).expression expr)) ?_ i x
  intro rule p args ih
  cases rule
  · exact congrArg (RuleExpr.app (R := finishRuleData T) FinishSymbol.coefficients (Parameters.map R (g.comp f) p)) (funext ih)
  · exact congrArg (RuleExpr.app (R := finishRuleData T) FinishSymbol.write p) (funext ih)

/-- The syntax quotient action over the identity is the identity, on every comparison. -/
theorem finishSyntaxBaseChange_id :
    finishSyntaxBaseChange R (RingHom.id R) = 𝟭 (SyntaxGroupoid (finishPresentation R)) := by
  refine CategoryTheory.Functor.ext (fun x => ?_) (h_map := ?_)
  · let e := x.as.as.candidate
    have h : (finishRuleBaseChange R (RingHom.id R)).candidate e = e :=
      Subtype.ext (finishExpr_map_id R e.val)
    exact congrArg (fun e => (⟨⟨⟨e⟩⟩⟩ : SyntaxGroupoid (finishPresentation R))) h
  · intro x y a
    exact (finishSyntaxHomSubsingleton R _ _).elim _ _

/-- Coefficient maps compose on the syntax quotient, including every comparison. -/
theorem finishSyntaxBaseChange_comp (f : R →+* S) (g : S →+* T) :
    finishSyntaxBaseChange R (g.comp f) =
      finishSyntaxBaseChange R f ⋙ finishSyntaxBaseChange S g := by
  refine CategoryTheory.Functor.ext (fun x => ?_) (h_map := ?_)
  · let e := x.as.as.candidate
    have h : (finishRuleBaseChange R (g.comp f)).candidate e =
        (finishRuleBaseChange S g).candidate ((finishRuleBaseChange R f).candidate e) :=
      Subtype.ext (finishExpr_map_comp R f g e.val)
    exact congrArg (fun e => (⟨⟨⟨e⟩⟩⟩ : SyntaxGroupoid (finishPresentation T))) h
  · intro x y a
    exact (finishSyntaxHomSubsingleton T _ _).elim _ _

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
  change (writeFinish S (Parameters.map R f p)).finishOp (f z.1, f z.2.1, f z.2.2) = _
  rw [writeFinish_finishOp]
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

/-- The base ring acts through the candidate ring on the localization.
Use `open scoped SHIGURE.ConstrainedChanges.PhaseLedger` outside this namespace
to form the same algebra-valued point types as the finish readout. -/
scoped instance unitCandidateAlgebra : Algebra k (UnitCandidateRing k) :=
  ((algebraMap (CandidateRing k) (UnitCandidateRing k)).comp (algebraMap k (CandidateRing k))).toAlgebra

/-- The base ring acts through the polynomial coefficients on the Laurent localization.
Use `open scoped SHIGURE.ConstrainedChanges.PhaseLedger` outside this namespace
to form the same algebra-valued point types as the torus readout. -/
scoped instance torusAlgebra : Algebra k (TorusRing k) :=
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

/-- Point map for Example 8.15. Compatibility of the two coefficient maps makes precomposition along
the localization a map of algebra points. -/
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

/-- Restrict a point of the unit open to its affine candidate to check naturality of the point
correspondence in Example 8.15. -/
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

/-- The torus equivalence sends the localized delta coordinate to the first Laurent coordinate. -/
theorem finishUnitTorusAlgEquiv_delta :
    finishUnitTorusAlgEquiv k (algebraMap (CandidateRing k) (UnitCandidateRing k)
      (Ideal.Quotient.mk _ (MvPolynomial.X 0))) =
        algebraMap (MvPolynomial (Fin 2) k) (TorusRing k) (MvPolynomial.X 0) :=
  (Classical.choose_spec (unit_candidate_ring_iso k)).2.1

/-- The torus equivalence sends the localized mu coordinate to the second Laurent coordinate. -/
theorem finishUnitTorusAlgEquiv_mu :
    finishUnitTorusAlgEquiv k (algebraMap (CandidateRing k) (UnitCandidateRing k)
      (Ideal.Quotient.mk _ (MvPolynomial.X 1))) =
        algebraMap (MvPolynomial (Fin 2) k) (TorusRing k) (MvPolynomial.X 1) :=
  (Classical.choose_spec (unit_candidate_ring_iso k)).2.2.1

/-- The torus equivalence sends the localized rho coordinate to one. -/
theorem finishUnitTorusAlgEquiv_rho :
    finishUnitTorusAlgEquiv k (algebraMap (CandidateRing k) (UnitCandidateRing k)
      (Ideal.Quotient.mk _ (MvPolynomial.X 2))) = 1 :=
  (Classical.choose_spec (unit_candidate_ring_iso k)).2.2.2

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
  refine ⟨fun z => ?_, ⟨fun f => ?_⟩⟩
  · simpa only [writeFinish_finishOp] using mu_zero_finish_independent R delta 0 1 z
  · exact named_parameters_distinct R delta (congrArg FinishRecord.parameters
      (FinishComparison.record_eq R f))

end SHIGURE.ConstrainedChanges.PhaseLedger
