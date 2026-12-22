import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelLawCoordinates
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelReconstruction
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelTableCharts

/-!
# The written Law test as equations over the minor chart ring

On a joint chart of Theorem 23.10 the primitive matrices are computed
from the proposed public entries, the empty-word incidence maps and
the inverses of the chosen minor blocks. The Law test evaluates each
written expression by matrix arithmetic over this ring.

## Implementation notes

The recursion on expressions has no word-length cutoff. The number
of primitive maps used for each expression is finite, even for an
infinite family of written Laws. Coordinate comparison with evaluation
of actual sheaf maps proves the test in both directions.
-/

namespace SHIGURE.MinimalScheme.HankelTable

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SHIGURE.Minimal SHIGURE.SchemeDescent

noncomputable section

universe u

variable {S : Type u} {Op : S → S → Type u} {X : Scheme.{u}}
variable {p q n : S → ℕ} {d : ℕ} {k : Type u} [CommRing k]

/-- The prescribed number of local coordinates at each typed port. -/
def portSize (p q n : S → ℕ) : LinearPort S → ℕ
  | .state s => n s
  | .input s => p s
  | .output s => q s

variable [Fintype S] [∀ s t, Finite (Op s t)]
variable (a : HankelTable X Op p q d) (U : X.affineOpens) (c : Pivots Op p q n d)

/-- Read the input from the empty word of the selected row matrix. -/
def inputMatrix (s : S) : Matrix (Fin (n s)) (Fin (p s)) Γ(X, U.1) :=
  HankelChart.projection (c s) (a.matrix U.1 s) *
    framedMatrix (Iso.refl _) (inputFrame X Op p s d) (wordColumn X p (emptyColumn Op s d)) U.1

/-- Read the observation from the empty row of the image inclusion. -/
def observeMatrix (s : S) : Matrix (Fin (q s)) (Fin (n s)) Γ(X, U.1) :=
  framedMatrix (outputFrame X Op q s d) (Iso.refl _) (wordRow X q (emptyRow Op s d)) U.1 *
    HankelChart.inclusion (c s) (a.matrix U.1 s)

/-- The operation acts on the selected rows by lifting with the inverse
source pivot, applying the shifted map and reading the target pivot rows. -/
def operationMatrix {s t : S} (e : Op s t) : Matrix (Fin (n t)) (Fin (n s)) Γ(X, U.1) :=
  HankelChart.operation (c s) (c t) (a.matrix U.1 s) (a.shiftedMatrix U.1 e)

/-- Compute the matrix of an arbitrary written expression from the three
primitive matrices over the actual chart ring. -/
def expressionMatrix (b : X ⟶ Spec (CommRingCat.of k)) :
    {i j : LinearPort S} → LinearExpression k Op i j →
      Matrix (Fin (portSize p q n j)) (Fin (portSize p q n i)) Γ(X, U.1)
  | _, _, .zero => 0
  | _, _, .id _ => 1
  | _, _, .input s => a.inputMatrix U c s
  | _, _, .operation e => a.operationMatrix U c e
  | _, _, .observe s => a.observeMatrix U c s
  | _, _, .add f g => expressionMatrix b f + expressionMatrix b g
  | _, _, .smul r f => RealizationFamilies.sectionBaseMap b U.1 r • expressionMatrix b f
  | _, _, .comp f g => expressionMatrix b g * expressionMatrix b f

/-- All original Law equations as matrix equalities computed from the table.
This definition contains no sheaf of states or realization hypothesis. -/
def LawTests (P : LinearLawPresentation k Op) (b : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∀ i : P.Index, a.expressionMatrix U c b (P.law i).left =
    a.expressionMatrix U c b (P.law i).right

variable {c}

/-- State ports use the pivot basis, input and output ports keep their
fixed frames. -/
def portCoordinates (hm : a.Minors n) (hc : a.Chart U c) (hs : a.Shifts) :
    ∀ i : LinearPort S, (sheafAtPort (a.reconstruct hs) i).val.obj (op U.1) ≃ₗ[Γ(X, U.1)]
      (Fin (portSize p q n i) → Γ(X, U.1))
  | .state s => HankelChart.imageCoordinates U _ _ _ (hm s) (hc s)
  | .input s => portSections (Iso.refl (freeModule X (p s))) U.1
  | .output s => portSections (Iso.refl (freeModule X (q s))) U.1

/-- Matrix arithmetic on the chart agrees with evaluating the original
expression as a map of sheaves in the reconstructed system. -/
theorem expressionMatrix_eq (hm : a.Minors n) (hc : a.Chart U c)
    (hs : a.Shifts) (b : X ⟶ Spec (CommRingCat.of k)) {i j : LinearPort S}
    (e : LinearExpression k Op i j) :
    a.expressionMatrix U c b e =
      HankelChart.sectionMatrix U (a.portCoordinates U hm hc hs i)
        (a.portCoordinates U hm hc hs j) (evaluateSheafLinearExpression b (a.reconstruct hs) e) := by
  induction e with
  | zero => exact (HankelChart.sectionMatrix_zero U _ _).symm
  | id => exact (HankelChart.sectionMatrix_id U _).symm
  | input s =>
    change a.inputMatrix U c s =
      HankelChart.sectionMatrix U (portSections (Iso.refl (freeModule X (p s))) U.1)
        (HankelChart.imageCoordinates U _ _ _ (hm s) (hc s))
        (wordColumn X p (emptyColumn Op s d) ≫ factorThruImage (a.hankelMap s))
    rw [HankelChart.sectionMatrix_comp _ _ (portSections (inputFrame X Op p s d) U.1),
      HankelChart.imageCoordinates_projection, HankelChart.sectionMatrix_framed]
    rfl
  | @operation s t e =>
    exact (HankelChart.imageCoordinates_operation U _ _ _ _ _ _
      (hm s) (hm t) (hc s) (hc t) (hs.operation e) (a.shiftedHankelMap e)
      (hs.operation_fac e)).symm
  | observe s =>
    change a.observeMatrix U c s =
      HankelChart.sectionMatrix U (HankelChart.imageCoordinates U _ _ _ (hm s) (hc s))
        (portSections (Iso.refl (freeModule X (q s))) U.1)
        (image.ι (a.hankelMap s) ≫ wordRow X q (emptyRow Op s d))
    rw [HankelChart.sectionMatrix_comp _ _ (portSections (outputFrame X Op q s d) U.1),
      HankelChart.imageCoordinates_inclusion, HankelChart.sectionMatrix_framed]
    rfl
  | add f g hf hg =>
    rw [expressionMatrix, hf, hg]
    exact (HankelChart.sectionMatrix_add U _ _ _ _).symm
  | smul r f hf =>
    rw [expressionMatrix, hf]
    exact (HankelChart.sectionMatrix_smul U b _ _ r _).symm
  | @comp i j l f g hf hg =>
    rw [expressionMatrix, hf, hg]
    exact (HankelChart.sectionMatrix_comp U _ (a.portCoordinates U hm hc hs j) _ _ _).symm

/-- Every written Law can be tested on the matrices of one chart in place
of the actual affine section maps. -/
theorem lawTests_iff_sections (hm : a.Minors n) (hc : a.Chart U c)
    (hs : a.Shifts) (P : LinearLawPresentation k Op) (b : X ⟶ Spec (CommRingCat.of k)) :
    a.LawTests U c P b ↔ ∀ i : P.Index,
      (evaluateSheafLinearExpression b (a.reconstruct hs) (P.law i).left).val.app (op U.1) =
        (evaluateSheafLinearExpression b (a.reconstruct hs) (P.law i).right).val.app (op U.1) := by
  apply forall_congr'
  intro i
  rw [a.expressionMatrix_eq U hm hc hs, a.expressionMatrix_eq U hm hc hs,
    HankelChart.sectionMatrix_eq_iff]

variable {P : LinearLawPresentation k Op} {b : X ⟶ Spec (CommRingCat.of k)}

/-- The three explicit chart tests on a given affine neighbourhood. Every
operation and Law matrix is computed from the original proposed entries. -/
def ChartTests (c : Pivots Op p q n d) (P : LinearLawPresentation k Op)
    (b : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  a.Chart U c ∧ a.ShiftTests U c ∧ a.LawTests U c P b

/-- Theorem 23.10, the equations and principal opens formulation. At a
point choose one invertible minor per sort. Test the higher minors, both
shift equations and the original Law matrices in that neighbourhood.
No passage to residue fields occurs in these tests. -/
theorem valid_iff_charts (a : HankelTable X Op p q (wordBound n)) :
    a.Valid (n := n) P b ↔ ∀ x : X, ∃ V : X.affineOpens, x ∈ V.1 ∧
      ∃ D : Pivots Op p q n (wordBound n), a.ChartTests V D P b := by
  constructor
  · intro h x
    obtain ⟨V, hx, D, hd⟩ := a.minors_iff_charts.mp h.minors x
    refine ⟨V, hx, D, hd, a.shiftTests_of_shifts h.minors h.shifts V hd, ?_⟩
    apply (a.lawTests_iff_sections V h.minors hd h.shifts P b).mpr
    intro i
    exact congrArg (fun z => z.val.app (op V.1))
      ((satisfiesLinearLaws_iff_sheaf P b _).mp h.laws i)
  · intro h
    obtain ⟨hm, hs⟩ := (a.minors_shifts_iff_charts (n := n)).mpr (fun x => by
      obtain ⟨V, hx, D, hd, ht, _⟩ := h x
      exact ⟨V, hx, D, hd, ht⟩)
    refine ⟨hm, hs, (satisfiesLinearLaws_iff_sheaf P b _).mpr ?_⟩
    intro i
    have hqc (j : LinearPort S) : IsQuasiCoherentModule (sheafAtPort (a.reconstruct hs) j) := by
      cases j with
      | state s => exact (a.reconstruct_ranks hm hs s).1.quasiCoherent
      | input s => exact (freeModule_isFiniteLocallyFree X (p s)).quasiCoherent
      | output s => exact (freeModule_isFiniteLocallyFree X (q s)).quasiCoherent
    apply HankelChart.eq_of_affine_section_cover _ _ (hqc _) (hqc _)
    intro x
    obtain ⟨V, hx, D, hd, _, hl⟩ := h x
    exact ⟨V, hx, (a.lawTests_iff_sections V hm hd hs P b).mp hl i⟩

/-- Full existence criterion in matrix coordinates on valid minor charts. -/
theorem charts_iff_exists (a : HankelTable X Op p q (wordBound n)) (hpos : 0 < ∑ s, n s) :
    (∀ x : X, ∃ V : X.affineOpens, x ∈ V.1 ∧
      ∃ D : Pivots Op p q n (wordBound n), a.ChartTests V D P b) ↔
        ∃ C : MinimalRealization P p q n b, publicTable C.obj (wordBound n) = a :=
  a.valid_iff_charts.symm.trans (a.valid_iff_exists hpos)

end

end SHIGURE.MinimalScheme.HankelTable
