import Formal.SHIGURE.Part7.LocalReconstruction.LedgerGraphs
import Formal.SHIGURE.Part6.ObservationSufficiency.Ledger

/-! # The two parameters hidden from the public balance

## Implementation notes

Fix the state basis used for the original operations and impose the public
sum map itself at every test algebra. The two experiments from Example 20.3
read the first coordinates at state zero and input one directly from the
primitive tables. We prove they give the inverse on the entire fixed fiber,
including all six entries and every graph test. Solve the two equations
on six scalar entries before transporting along the equivalence of records.
This keeps the finite coordinate calculation independent of the much
larger families of graphs on all test algebras.
-/

universe u

namespace SHIGURE.Reconstruction.SplitLedger

open SemanticChanges SemanticChanges.CompletionCandidates

noncomputable section

variable {R : Type u} [CommRing R]

/-- Before fixing the projection, the original six-variable coordinate ring
represents all primitive operation tables over each coefficient algebra. -/
def coordinateTables (K S : Type u) [CommRing K] [CommRing S] [Algebra K S] :
    (LedgerCoordinateRing K →ₐ[K] S) ≃ Record S :=
  (ledgerCoordinatePointEquiv K S).trans records

/-- The six entries read from the graph are the original quotient coordinates. -/
theorem coordinate_slot (K : Type u) [CommRing K] [Algebra K R]
    (q : LedgerCoordinateRing K →ₐ[K] R) (j : Fin 6) :
    (coordinateTables K R q).val.coefficients j = q (ledgerCoordinate K j) := by
  change ledgerRawCoefficients (Raw.read (ledgerCoordinatePointEquiv K R q).val).data j = _
  rw [Raw.data_read, ledgerCoordinatePointEquiv_coefficients]

/-- The entire six-variable correspondence commutes with arbitrary base change. -/
theorem coordinate_change {K S : Type u} [CommRing K] [CommRing S] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (q : LedgerCoordinateRing K →ₐ[K] R) :
    (coordinateTables K S (φ.comp q)).val = (coordinateTables K R q).val.change φ.toRingHom := by
  apply Raw.entries.symm.injective
  change (coordinateTables K S (φ.comp q)).val.coefficients =
    ((coordinateTables K R q).val.change φ.toRingHom).coefficients
  rw [Raw.coefficients_change]
  funext j
  rw [Function.comp_apply, coordinate_slot, coordinate_slot, AlgHom.comp_apply]
  rfl

/-- The fixed projection condition on the graph, before extracting coordinates. -/
def IsSum (G : Record R) : Prop :=
  ∀ (A : CommAlgCat.{u} R) (x : Fin 2 → A), G.val.data.read A x = x 0 + x 1

/-- Test the two basis vectors for necessity and every algebra for sufficiency. -/
theorem isSum_iff (G : Record R) :
    IsSum G ↔ G.val.coefficients 0 = 1 ∧ G.val.coefficients 1 = 1 := by
  have readout (A : CommAlgCat.{u} R) (x : Fin 2 → A) :
      G.val.data.read A x =
        algebraMap R A (G.val.coefficients 0) * x 0 +
          algebraMap R A (G.val.coefficients 1) * x 1 := by
    have e := ledger_p_app G.val.coefficients A x
    rw [show ledgerRawOfCoefficients G.val.coefficients = G.val.data from
      ledgerRawOfCoefficients_extract _] at e
    exact e
  constructor
  · intro h
    have e (x : Fin 2 → R) :
        G.val.coefficients 0 * x 0 + G.val.coefficients 1 * x 1 = x 0 + x 1 :=
      (readout (CommAlgCat.of R R) x).symm.trans (h (CommAlgCat.of R R) x)
    simpa using And.intro (e ![1, 0]) (e ![0, 1])
  · rintro ⟨a, b⟩ A x
    rw [readout, a, b, map_one, one_mul, one_mul]

/-- All records in the prescribed basis with the prescribed sum projection. -/
abbrev Fixed (R : Type u) [CommRing R] := {G : Record R // IsSum G}

namespace Fixed

/-- Read the two first-coordinate trials from the independent state graphs. -/
def trials (G : Fixed R) : R × R :=
  let A := CommAlgCat.of R R
  (G.val.val.steps.apply (A, .apply) (0, 1) 0, G.val.val.steps.apply (A, .compact) (0, 1) 0)

/-- The integer responses at the public interface agree for distinct
records, while the internal experiments detect their different coordinates. -/
theorem hidden :
    (∀ (v : Fin 2 → ℤ) (a t : ℤ),
      let D := (ledgerSplitData (0 : ℤ) 0).val
      let E := (ledgerSplitData (1 : ℤ) 1).val
      D.read ℤ (D.step ℤ .apply v a) = E.read ℤ (E.step ℤ .apply v a) ∧
        D.read ℤ (D.step ℤ .compact v t) = E.read ℤ (E.step ℤ .compact v t)) ∧
      (ledgerSplitData (0 : ℤ) 0).val.step ℤ .apply 0 1 0 ≠
        (ledgerSplitData (1 : ℤ) 1).val.step ℤ .apply 0 1 0 := by
  constructor
  · intro v a t
    simp only [Query.Ledger.read_apply, Query.Ledger.read_compact, and_self]
  · rw [(Query.Ledger.first_coordinates (0 : ℤ) 0).1, (Query.Ledger.first_coordinates (1 : ℤ) 1).1]
    exact zero_ne_one

/-- Read the Part 3 model over any ring, retaining both operations and observations. -/
def split (z : R × R) : Fixed R :=
  ⟨records (ledgerSplitData z.1 z.2), by
    intro A x
    change (Raw.read (ledgerSplitData z.1 z.2).val).data.read A x = _
    rw [Raw.data_read]
    exact ledgerSplit_nativeArrow_state _ _ A x⟩

/-- Both trials use exactly the native inputs of Example 20.3. -/
theorem trials_split (z : R × R) : (split z).trials = z := by
  change ((Raw.read (ledgerSplitData z.1 z.2).val).steps.apply
      (CommAlgCat.of R R, .apply) (0, 1) 0,
    (Raw.read (ledgerSplitData z.1 z.2).val).steps.apply
      (CommAlgCat.of R R, .compact) (0, 1) 0) = z
  have trial (op : CopyingLedgerExamples.OperationName.{u}) :=
    (Raw.read (ledgerSplitData z.1 z.2).val).step (CommAlgCat.of R R) op 0 1
  simp only [Raw.data_read] at trial
  have h := Query.Ledger.first_coordinates z.1 z.2
  exact Prod.ext ((congrFun (trial .apply) 0).trans h.1)
    ((congrFun (trial .compact) 0).trans h.2)

/-- With the first two entries fixed, the two preservation equations
determine the remaining entries from the two first coordinates. -/
theorem split_coefficients (c : LedgerCoefficients R) (ha : c.val 0 = 1)
    (hb : c.val 1 = 1) : ledgerSplitCoefficients (c.val 2) (c.val 4) = c := by
  obtain ⟨i, j⟩ := c.property
  rw [ha, hb, one_mul, one_mul] at i j
  have hd : c.val 3 = 1 - c.val 2 := eq_sub_iff_add_eq.mpr ((add_comm _ _).trans i)
  have hs : c.val 5 = -c.val 4 := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans j)
  apply Subtype.ext
  change ![1, 1, c.val 2, 1 - c.val 2, c.val 4, -c.val 4] = c.val
  funext k
  fin_cases k
  · exact ha.symm
  · exact hb.symm
  · rfl
  · exact hd.symm
  · rfl
  · exact hs.symm

/-- Every sum-projection record comes from the two extracted entries.
Apply the coefficient calculation before interpreting any of the graphs. -/
theorem exists_split (G : Fixed R) : ∃ z, split z = G := by
  let c := solutions.symm G.val
  have h := (isSum_iff G.val).mp G.property
  have hc : c.val 0 = 1 ∧ c.val 1 = 1 := by
    rw [show c.val = _ from solutions_entries G.val]
    exact h
  refine ⟨(c.val 2, c.val 4), Subtype.ext ?_⟩
  change solutions (ledgerSplitCoefficients (c.val 2) (c.val 4)) = G.val
  exact (congrArg solutions (split_coefficients c hc.1 hc.2)).trans
    (solutions.apply_symm_apply G.val)

/-- The complete parameter plane, with the two original trials as its inverse. -/
def parameters : R × R ≃ Fixed R where
  toFun := split
  invFun := trials
  left_inv := trials_split
  right_inv G := by
    obtain ⟨z, rfl⟩ := G.exists_split
    rw [trials_split]

/-- Readout of the complete three-map model from just the two primitive trials. -/
theorem model (G : Fixed R) :
    records.symm G.val = ledgerSplitData G.trials.1 G.trials.2 := by
  obtain ⟨z, rfl⟩ := G.exists_split
  rw [trials_split]
  exact records.symm_apply_apply _

/-- The two recovered columns act by their displayed entries on every test algebra. -/
theorem columns (G : Fixed R) (A : CommAlgCat.{u} R) (a : A) :
    (fun k : Fin 2 => G.val.val.i.graph.app A (fun _ => a) ⟨k⟩) =
      ![algebraMap R A G.trials.1 * a, algebraMap R A (1 - G.trials.1) * a] ∧
    (fun k : Fin 2 => G.val.val.j.graph.app A (fun _ => a) ⟨k⟩) =
      ![algebraMap R A G.trials.2 * a, algebraMap R A (-G.trials.2) * a] := by
  change (fun k : Fin 2 => (records.symm G.val).val.i.app A (fun _ => a) ⟨k⟩) = _ ∧
    (fun k : Fin 2 => (records.symm G.val).val.j.app A (fun _ => a) ⟨k⟩) = _
  rw [G.model]
  exact ⟨ledgerSplit_i_coordinates _ _ _ _, ledgerSplit_j_coordinates _ _ _ _⟩

/-- Projection from the recovered graph after any original word yields the
translated actual execution, including every compaction and the empty path. -/
theorem words (G : Fixed R)
    (w : @Quiver.Path (Ledger.SplitSort R) (Ledger.splitQuiver R)
      Ledger.SplitSort.state Ledger.SplitSort.state)
    (x : R × R) (hx : ((Ledger.split R G.trials.1 G.trials.2).run w x).Dom) :
    G.val.val.data.read R ((finTwoArrowEquiv R).symm
      (((Ledger.split R G.trials.1 G.trials.2).run w x).get hx)) =
    ((Ledger.atomic R).run ((Ledger.translation R).word w) (x.1 + x.2)).get
      (run_dom_forward (Ledger.projection R G.trials.1 G.trials.2)
        (Ledger.projection_forward R G.trials.1 G.trials.2) w x hx) := by
  have h : G.val.val.data = (ledgerSplitData G.trials.1 G.trials.2).val :=
    congrArg Subtype.val G.model
  rw [h]
  exact ledgerSplit_nativeArrow_all_words _ _ w x hx

/-- Even public observations after arbitrary words cannot distinguish the
two parameter pairs when started at the same original state. -/
theorem public_words (G H : Fixed R)
    (w : @Quiver.Path (Ledger.SplitSort R) (Ledger.splitQuiver R)
      Ledger.SplitSort.state Ledger.SplitSort.state)
    (x : R × R) (hg : ((Ledger.split R G.trials.1 G.trials.2).run w x).Dom)
    (hh : ((Ledger.split R H.trials.1 H.trials.2).run w x).Dom) :
    G.val.val.data.read R ((finTwoArrowEquiv R).symm
      (((Ledger.split R G.trials.1 G.trials.2).run w x).get hg)) =
    H.val.val.data.read R ((finTwoArrowEquiv R).symm
      (((Ledger.split R H.trials.1 H.trials.2).run w x).get hh)) :=
  (G.words w x hg).trans (H.words w x hh).symm

/-- Public balances after either experiment agree for any pair of fixed records. -/
theorem public_steps (G H : Fixed R) (v : Fin 2 → R) (a t : R) :
    let D := G.val.val.data
    let E := H.val.val.data
    D.read R (D.step R .apply v a) = E.read R (E.step R .apply v a) ∧
      D.read R (D.step R .compact v t) = E.read R (E.step R .compact v t) := by
  have e (P : Fixed R) :
      P.val.val.data = (ledgerSplitData P.trials.1 P.trials.2).val :=
    congrArg Subtype.val P.model
  simp only [e G, e H, Query.Ledger.read_apply, Query.Ledger.read_compact, and_self]

/-- Nevertheless, the two primitive trials distinguish all fixed records. -/
theorem trials_injective : Function.Injective (trials (R := R)) :=
  parameters.symm.injective

open MvPolynomial

/-- The actual two-stage quotient coordinates give exactly the two observed scalars. -/
def fiberParameters (K S : Type u) [CommRing K] [CommRing S] [Algebra K S] :
    (LedgerFixedProjectionRing K →ₐ[K] S) ≃ S × S where
  toFun f := (ledgerFiberParameters K S f 0, ledgerFiberParameters K S f 1)
  invFun z := (aeval ![z.1, z.2]).comp (ledgerFixedProjectionAlgEquiv K).toAlgHom
  left_inv f := by
    let e := ledgerFixedProjectionAlgEquiv K
    have h : aeval ![ledgerFiberParameters K S f 0, ledgerFiberParameters K S f 1] =
        f.comp e.symm.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro k
      rw [aeval_X]
      fin_cases k <;> rfl
    change (aeval ![ledgerFiberParameters K S f 0, ledgerFiberParameters K S f 1]).comp
      e.toAlgHom = f
    rw [h]
    exact AlgHom.ext fun x => congrArg f (e.symm_apply_apply x)
  right_inv z := by
    dsimp only
    rw [ledgerFiberParameters_coordinates]
    apply Prod.ext
    · change aeval ![z.1, z.2] (ledgerFixedProjectionAlgEquiv K (ledgerFixedCoordinate K 2)) = z.1
      rw [ledgerFixedProjectionAlgEquiv_coordinate]
      exact aeval_X (R := K) ![z.1, z.2] 0
    · change aeval ![z.1, z.2] (ledgerFixedProjectionAlgEquiv K (ledgerFixedCoordinate K 4)) = z.2
      rw [ledgerFixedProjectionAlgEquiv_coordinate]
      exact aeval_X (R := K) ![z.1, z.2] 1

/-- The affine fixed-projection fiber represents the whole primitive table. -/
def points (K S : Type u) [CommRing K] [CommRing S] [Algebra K S] :
    (LedgerFixedProjectionRing K →ₐ[K] S) ≃ Fixed S :=
  (fiberParameters K S).trans parameters

/-- The fixed table gives the same original whole triple as the six-variable point. -/
theorem points_model (K : Type u) [CommRing K] [Algebra K R]
    (f : LedgerFixedProjectionRing K →ₐ[K] R) :
    records.symm (points K R f).val =
      ledgerCoordinatePointEquiv K R (f.comp (Ideal.Quotient.mkₐ K (ledgerFixedProjectionIdeal K))) := by
  rw [ledgerFiberPoint_data]
  exact records.symm_apply_apply _

/-- Forgetting the projection condition keeps the original six coordinate functions. -/
theorem points_val (K : Type u) [CommRing K] [Algebra K R]
    (f : LedgerFixedProjectionRing K →ₐ[K] R) :
    (points K R f).val =
      coordinateTables K R (f.comp (Ideal.Quotient.mkₐ K (ledgerFixedProjectionIdeal K))) :=
  records.symm.injective ((points_model K f).trans (records.symm_apply_apply _).symm)

/-- The fixed-projection correspondence restricts the same six-variable transport. -/
theorem points_change {K S : Type u} [CommRing K] [CommRing S] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (f : LedgerFixedProjectionRing K →ₐ[K] R) :
    (points K S (φ.comp f)).val.val = (points K R f).val.val.change φ.toRingHom := by
  rw [points_val, points_val]
  exact coordinate_change φ (f.comp (Ideal.Quotient.mkₐ K (ledgerFixedProjectionIdeal K)))

end Fixed

end

end SHIGURE.Reconstruction.SplitLedger
