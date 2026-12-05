import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.LedgerFixedProjectionFiber

/-! # Original ledger candidates and every parameterized execution word

The independent candidate maps agree with the original ledger's sum,
splitting and compaction maps. The native two-coordinate state and the
original pair state are compared by the existing finite-function equivalence.
The established all-word and observation theorems then apply to the actual
candidate arrow, including every compaction and the empty word.

## Implementation notes

No execution system or translation is defined again. The original actual
model arrow and original partial-system operations are connected first.
The fixed-fiber algebra isomorphism also supplies the two parameters of
every point of the original fixed-projection fiber.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.CompletionCandidates

open CategoryTheory MvPolynomial

variable {R : Type u} [CommRing R]

/-- The independently supplied update map of each lambda/mu candidate retains its original two coordinates on all algebras. -/
theorem ledgerSplit_i_coordinates (lam mu : R) (S : Type u) [CommRing S] [Algebra R S] (a : S) :
    (fun k : Fin 2 => (ledgerSplitData lam mu).val.i.app S (fun _ => a) ⟨k⟩) =
      ![algebraMap R S lam * a, algebraMap R S (1 - lam) * a] := by
  change (fun k : Fin 2 => (ledgerRawOfCoefficients (ledgerSplitCoefficients lam mu).val).i.app S
    (fun _ => a) ⟨k⟩) = _
  rw [ledger_i_app]
  rfl

/-- The independently supplied compaction map retains its original kernel direction on all algebras. -/
theorem ledgerSplit_j_coordinates (lam mu : R) (S : Type u) [CommRing S] [Algebra R S] (a : S) :
    (fun k : Fin 2 => (ledgerSplitData lam mu).val.j.app S (fun _ => a) ⟨k⟩) =
      ![algebraMap R S mu * a, algebraMap R S (-mu) * a] := by
  change (fun k : Fin 2 => (ledgerRawOfCoefficients (ledgerSplitCoefficients lam mu).val).j.app S
    (fun _ => a) ⟨k⟩) = _
  rw [ledger_j_app]
  rfl

/-- The original candidate's independent readout is exactly the original ledger observation on its pair state. -/
theorem ledgerSplit_read_pair (lam mu : R) (v : Fin 2 → R) :
    (ledgerSplitData lam mu).val.read R v = Ledger.splitRead R (finTwoArrowEquiv R v) :=
  ledgerSplit_nativeArrow_state lam mu R v

/-- Both actual parameterized native primitives are the original ledger's primitives under the finite-function/pair equivalence. -/
theorem ledgerSplit_step_pair (lam mu : R) (op : CopyingLedgerExamples.OperationName.{u})
    (v : Fin 2 → R) (a : R) :
    finTwoArrowEquiv R ((ledgerSplitData lam mu).val.step R op v a) =
      CopyingLedgerExamples.splitStep R lam mu op (finTwoArrowEquiv R v) a := by
  cases op with
  | apply =>
    change finTwoArrowEquiv R
      (v + fun k => (ledgerSplitData lam mu).val.i.app R (fun _ => a) ⟨k⟩) = _
    rw [ledgerSplit_i_coordinates]
    rfl
  | compact =>
    change finTwoArrowEquiv R
      (v + fun k => (ledgerSplitData lam mu).val.j.app R (fun _ => a) ⟨k⟩) = _
    rw [ledgerSplit_j_coordinates]
    apply Prod.ext
    · rfl
    · change v 1 + (-mu) * a = v 1 - mu * a
      rw [neg_mul, sub_eq_add_neg]

/-- The actual candidate update is the original split partial-system update with the same external parameter. -/
theorem ledgerSplit_apply_partialStep (lam mu a : R) (v : Fin 2 → R) :
    (Ledger.split R lam mu).step
        (s := Ledger.SplitSort.state) (t := Ledger.SplitSort.state) (.apply a) (finTwoArrowEquiv R v) =
      Part.some (finTwoArrowEquiv R ((ledgerSplitData lam mu).val.step R .apply v a)) := by
  change Part.some (CopyingLedgerExamples.splitStep R lam mu .apply (finTwoArrowEquiv R v) a) = _
  exact congrArg Part.some (ledgerSplit_step_pair lam mu .apply v a).symm

/-- The actual candidate compaction is the original split partial-system step translated to the empty execution word. -/
theorem ledgerSplit_compact_partialStep (lam mu a : R) (v : Fin 2 → R) :
    (Ledger.split R lam mu).step
        (s := Ledger.SplitSort.state) (t := Ledger.SplitSort.state) (.compact a) (finTwoArrowEquiv R v) =
      Part.some (finTwoArrowEquiv R ((ledgerSplitData lam mu).val.step R .compact v a)) := by
  change Part.some (CopyingLedgerExamples.splitStep R lam mu .compact (finTwoArrowEquiv R v) a) = _
  exact congrArg Part.some (ledgerSplit_step_pair lam mu .compact v a).symm

/-- The native candidate arrow is the original actual ledger model arrow under the same state equivalence. -/
theorem ledgerSplit_nativeArrow_pair (lam mu : R) (v : Fin 2 → R) :
    ((ledgerSplitData lam mu).nativeArrow R).hom.onSort CopyingProjectionExamples.SortName.state v =
      (CopyingLedgerExamples.nativeArrow R lam mu).hom.onSort
        CopyingProjectionExamples.SortName.state (finTwoArrowEquiv R v) :=
  ledgerSplit_nativeArrow_state lam mu R v

/-- Reading a pair through the actual candidate arrow is precisely the original ledger's observation. -/
theorem ledgerSplit_nativeArrow_pair_inverse (lam mu : R) (x : R × R) :
    ((ledgerSplitData lam mu).nativeArrow R).hom.onSort CopyingProjectionExamples.SortName.state
        ((finTwoArrowEquiv R).symm x) = Ledger.splitRead R x := by
  rw [ledgerSplit_nativeArrow_state]
  rfl

/-- The actual independent candidate arrow agrees with the translated atomic execution after every original ledger word. -/
theorem ledgerSplit_nativeArrow_all_words (lam mu : R)
    (w : @Quiver.Path (Ledger.SplitSort R) (Ledger.splitQuiver R)
      Ledger.SplitSort.state Ledger.SplitSort.state)
    (x : R × R) (hx : ((Ledger.split R lam mu).run w x).Dom) :
    ((ledgerSplitData lam mu).nativeArrow R).hom.onSort CopyingProjectionExamples.SortName.state
        ((finTwoArrowEquiv R).symm (((Ledger.split R lam mu).run w x).get hx)) =
      ((Ledger.atomic R).run ((Ledger.translation R).word w) (x.1 + x.2)).get
        (run_dom_forward (Ledger.projection R lam mu) (Ledger.projection_forward R lam mu) w x hx) :=
  (ledgerSplit_nativeArrow_pair_inverse lam mu _).trans (Ledger.projection_word R lam mu w x hx)

/-- The actual observed candidate value is preserved after every original word, including the empty word and compaction. -/
theorem ledgerSplit_nativeArrow_all_word_observations (lam mu : R)
    (w : @Quiver.Path (Ledger.SplitSort R) (Ledger.splitQuiver R)
      Ledger.SplitSort.state Ledger.SplitSort.state)
    (x : R × R) (hx : ((Ledger.split R lam mu).run w x).Dom) :
    Ledger.atomicRead R (((Ledger.atomic R).run ((Ledger.translation R).word w) (Ledger.splitRead R x)).get
      (run_dom_forward (Ledger.projection R lam mu) (Ledger.projection_forward R lam mu) w x hx)) =
      ((ledgerSplitData lam mu).nativeArrow R).hom.onSort CopyingProjectionExamples.SortName.state
        ((finTwoArrowEquiv R).symm (((Ledger.split R lam mu).run w x).get hx)) :=
  (Ledger.projection_word_observation R lam mu w x hx).trans
    (ledgerSplit_nativeArrow_pair_inverse lam mu _).symm

/-- The represented six-variable point yields that same actual candidate arrow after every original execution word. -/
theorem ledgerSplitPoint_nativeArrow_all_words (K : Type u) [CommRing K] [Algebra K R] (lam mu : R)
    (w : @Quiver.Path (Ledger.SplitSort R) (Ledger.splitQuiver R)
      Ledger.SplitSort.state Ledger.SplitSort.state)
    (x : R × R) (hx : ((Ledger.split R lam mu).run w x).Dom) :
    ((ledgerCoordinatePointEquiv K R (ledgerSplitPoint K R lam mu)).nativeArrow R).hom.onSort
        CopyingProjectionExamples.SortName.state
        ((finTwoArrowEquiv R).symm (((Ledger.split R lam mu).run w x).get hx)) =
      ((Ledger.atomic R).run ((Ledger.translation R).word w) (x.1 + x.2)).get
        (run_dom_forward (Ledger.projection R lam mu) (Ledger.projection_forward R lam mu) w x hx) := by
  have whole := congrArg
    (fun D : LedgerLinearData R => (D.nativeArrow R).hom.onSort CopyingProjectionExamples.SortName.state
      ((finTwoArrowEquiv R).symm (((Ledger.split R lam mu).run w x).get hx)))
    (ledgerSplitPoint_data K R lam mu)
  exact whole.trans (ledgerSplit_nativeArrow_all_words lam mu w x hx)

variable (R)
variable (S : Type u) [CommRing S] [Algebra R S]

/-- Every actual fixed-fiber point supplies its two polynomial parameters through the inverse algebra isomorphism. -/
def ledgerFiberParameters (f : LedgerFixedProjectionRing R →ₐ[R] S) : Fin 2 → S :=
  fun k => f ((ledgerFixedProjectionAlgEquiv R).symm (X k))

/-- Reading the fiber's lambda/mu parameters is the original c/r coordinate readout. -/
theorem ledgerFiberParameters_coordinates (f : LedgerFixedProjectionRing R →ₐ[R] S) :
    ledgerFiberParameters R S f = ![f (ledgerFixedCoordinate R 2), f (ledgerFixedCoordinate R 4)] := by
  funext k
  rw [ledgerFiberParameters, ledgerFixedProjectionAlgEquiv_symm_X]
  fin_cases k <;> rfl

/-- The original six-coordinate point of every fixed fiber point is exactly its lambda/mu point as a whole homomorphism. -/
theorem ledgerFiberPoint_eq_split (f : LedgerFixedProjectionRing R →ₐ[R] S) :
    f.comp (Ideal.Quotient.mkₐ R (ledgerFixedProjectionIdeal R)) =
      ledgerSplitPoint R S (ledgerFiberParameters R S f 0) (ledgerFiberParameters R S f 1) := by
  apply (ledgerCoordinateCoefficientEquiv R S).injective
  apply Subtype.ext
  funext k
  rw [ledgerCoordinateCoefficientEquiv_apply, ledgerCoordinateCoefficientEquiv_apply, AlgHom.comp_apply,
    ledgerSplitPoint_coordinate]
  change f (ledgerFixedCoordinate R k) = _
  rw [ledgerFiberParameters_coordinates]
  fin_cases k
  · change f (ledgerFixedCoordinate R 0) = 1
    rw [ledgerFixedCoordinate_a, map_one]
  · change f (ledgerFixedCoordinate R 1) = 1
    rw [ledgerFixedCoordinate_b, map_one]
  · rfl
  · change f (ledgerFixedCoordinate R 3) = 1 - f (ledgerFixedCoordinate R 2)
    rw [ledgerFixedCoordinate_d, map_sub, map_one]
  · rfl
  · change f (ledgerFixedCoordinate R 5) = -f (ledgerFixedCoordinate R 4)
    rw [ledgerFixedCoordinate_s, map_neg]

/-- Every actual point of the original fixed-projection fiber yields the existing lambda/mu candidate as an entire independent triple. -/
theorem ledgerFiberPoint_data (f : LedgerFixedProjectionRing R →ₐ[R] S) :
    ledgerCoordinatePointEquiv R S (f.comp (Ideal.Quotient.mkₐ R (ledgerFixedProjectionIdeal R))) =
      ledgerSplitData (ledgerFiberParameters R S f 0) (ledgerFiberParameters R S f 1) := by
  rw [ledgerFiberPoint_eq_split]
  exact ledgerSplitPoint_data R S _ _

/-- Every actual fixed-fiber point is connected to all original execution words through its recovered entire native candidate. -/
theorem ledgerFiberPoint_nativeArrow_all_words (f : LedgerFixedProjectionRing R →ₐ[R] S)
    (w : @Quiver.Path (Ledger.SplitSort S) (Ledger.splitQuiver S)
      Ledger.SplitSort.state Ledger.SplitSort.state)
    (x : S × S)
    (hx : ((Ledger.split S (ledgerFiberParameters R S f 0) (ledgerFiberParameters R S f 1)).run w x).Dom) :
    ((ledgerCoordinatePointEquiv R S
        (f.comp (Ideal.Quotient.mkₐ R (ledgerFixedProjectionIdeal R)))).nativeArrow S).hom.onSort
        CopyingProjectionExamples.SortName.state
        ((finTwoArrowEquiv S).symm
          (((Ledger.split S (ledgerFiberParameters R S f 0) (ledgerFiberParameters R S f 1)).run w x).get hx)) =
      ((Ledger.atomic S).run ((Ledger.translation S).word w) (x.1 + x.2)).get
        (run_dom_forward (Ledger.projection S (ledgerFiberParameters R S f 0) (ledgerFiberParameters R S f 1))
          (Ledger.projection_forward S (ledgerFiberParameters R S f 0) (ledgerFiberParameters R S f 1)) w x hx) := by
  rw [ledgerFiberPoint_eq_split]
  exact ledgerSplitPoint_nativeArrow_all_words R _ _ w x hx

end SHIGURE.SemanticChanges.CompletionCandidates
