import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientPredicates
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientGluing

/-! # Overlap and coefficient tests for quotient algebra sheaves

## Implementation notes

The principal opens indexed by one and minus one both cover the whole
spectrum of the integers. On these two charts of the same integral line,
asking for the identity on one and erasure on the other violates actual
agreement on the intersection. Each individual chart still preserves the
scalars. To test scalar preservation itself we exchange the two integer
factors on the global open of their product ring.
-/

namespace SHIGURE.Reconstruction.ProjectiveEquation.Test

noncomputable section

/-- Two distinct indices for two trivializations on the same full open set. -/
def pair : Cover line line where
  opens := {1, -1}
  spans := (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (by simp))
  input i := ⟨frame.rank, frame.basis.baseChange (Localization.Away i.val)⟩
  output i := ⟨frame.rank, frame.basis.baseChange (Localization.Away i.val)⟩

/-- The empty list cannot be a cover of the same base. -/
theorem cover_tests : Nonempty (Cover line line) ∧ ¬ ∃ C : Cover line line, C.opens = ∅ := by
  refine ⟨⟨pair⟩, ?_⟩
  rintro ⟨C, he⟩
  have hs := C.spans
  rw [he, Finset.coe_empty, Ideal.span_empty] at hs
  exact bot_ne_top hs

/-- A substitution on a chart indexed by a unit determines the global graph. -/
theorem unit_detects (C : Cover line line) (i : C.opens) (hi : IsUnit i.val)
    {G H : Graph line line} (h : C.read G i = C.read H i) : G = H := by
  have hf : C.maps (C.read G) i = C.maps (C.read H) i :=
    congrArg ((C.input i).onSections (C.output i)) h
  rw [C.maps_read, C.maps_read] at hf
  apply (Graph.equiv line line).symm.injective
  change G.pull = H.pull
  apply AlgHom.ext
  intro x
  have he := DFunLike.congr_fun hf (algebraMap line.Coord (Affine.Sections ℤ line.Coord i.val) x)
  rw [Graph.algebra_localMap, Graph.algebra_localMap] at he
  exact (IsLocalization.atUnit line.Coord (Affine.Sections ℤ line.Coord i.val)
    _ (hi.map (algebraMap ℤ line.Coord))).injective he

/-- Each chart has a well-defined operation, with conflicting choices on their overlap. -/
def conflict : pair.Family :=
  fun i => if i.val = 1 then pair.read (Graph.identity line) i else pair.read erase.restricted i

/-- The two real polynomial charts cannot simultaneously have these restrictions. -/
theorem fails_overlap : ¬ pair.Compatible conflict := by
  intro h
  obtain ⟨G, he, _⟩ := pair.assemble conflict h
  let a : pair.opens := ⟨1, Finset.mem_insert_self (1 : ℤ) {-1}⟩
  let b : pair.opens := ⟨-1, Finset.mem_insert_of_mem (Finset.mem_singleton_self (-1 : ℤ))⟩
  have ha : pair.read G a = pair.read (Graph.identity line) a :=
    (congrFun he a).trans (if_pos rfl)
  have hb : pair.read G b = pair.read erase.restricted b :=
    (congrFun he b).trans (if_neg (show b.val ≠ 1 from by decide))
  exact distinct ((unit_detects pair a isUnit_one ha).symm.trans
    (unit_detects pair b isUnit_one.neg hb))

/-- Both the graph test and the section test distinguish coherent and conflicting choices.
All chart maps still send each base scalar to itself. -/
theorem overlap_tests :
    pair.Compatible (pair.read (Graph.identity line)) ∧ ¬ pair.Compatible conflict ∧
    Affine.Compatible (fun i : pair.opens => i.val) (pair.maps (pair.read (Graph.identity line))) ∧
    ¬ Affine.Compatible (fun i : pair.opens => i.val) (pair.maps conflict) ∧
    ∀ i : pair.opens, Cover.PreservesScalars (A := line.Coord) (B := line.Coord)
      i.val (pair.maps conflict i) :=
  ⟨pair.compatible_read _, fails_overlap, pair.compatible_read _, fails_overlap,
    pair.maps_preserve conflict⟩

local notation "R" => ℤ × ℤ
local notation "T" => Affine.Sections R R 1

/-- Localization at one identifies these sections with the actual coefficient ring. -/
def globalOpen : R ≃+* T :=
  (IsLocalization.atUnit R T (algebraMap R R 1) (isUnit_one.map _)).toRingEquiv

/-- Exchange the two integer factors of sections on this open. -/
def exchange : T →+* T :=
  ((globalOpen.symm.trans RingEquiv.prodComm).trans globalOpen).toRingHom

/-- The identity preserves all scalars. Exchange violates this already at one idempotent. -/
theorem scalar_tests :
    Cover.PreservesScalars (A := R) (B := R) (1 : R) (RingHom.id T) ∧
    ¬ Cover.PreservesScalars (A := R) (B := R) (1 : R) exchange := by
  refine ⟨fun _ => rfl, fun h => ?_⟩
  have e := h (0, 1)
  change globalOpen (RingEquiv.prodComm (globalOpen.symm (globalOpen (0, 1)))) =
    globalOpen (0, 1) at e
  rw [RingEquiv.symm_apply_apply] at e
  exact one_ne_zero (show (1 : ℤ) = 0 from congrArg Prod.fst (globalOpen.injective e))

end

end SHIGURE.Reconstruction.ProjectiveEquation.Test
