import Formal.SHIGURE.Part2.Copying.RowsAndLabels
import Formal.SHIGURE.Part2.StackQuantities.CopyingTuplePartition

/-! # Relabeling and finite tuples of copying labels

Label coefficients are natural under arbitrary maps of state sets. A finite
family of locally constant labels has a locally constant tuple whose coefficient
is the product of the original coefficients. The label sets themselves may be
infinite, and the coefficient ring may be the zero ring.
-/

namespace SHIGURE.StackQuantities.CopyingLabelTransport

open AlgebraicGeometry TopologicalSpace
open scoped BigOperators Classical

noncomputable section
universe u v w

section Relabel
variable {R : Type u} [CommRing R]

/-- The coefficient of a relabeled finite row sums all states in the
chosen target fiber, without assuming injectivity of the label map. -/
private theorem lmapDomain_coeff_sum {X Y : Type u} (f : X → Y) (a : X →₀ R) (y : Y) :
    (Finsupp.lmapDomain R R f a) y =
      a.sum (fun x r => r * if f x = y then 1 else 0) := by
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum_apply]
  unfold Finsupp.sum
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : f x = y <;> simp [h]

/-- Relabeling is a genuine copying-coalgebra map, so it retains all
three copying-row equations over every commutative coefficient ring. -/
private theorem isCopyRow_relabel {X Y : Type u} (f : X → Y)
    (l : LocallyConstant (Spec (CommRingCat.of R)) X) :
    Copying.IsCopyRow (Finsupp.lmapDomain R R f (Copying.labelCoefficients l)) := by
  change Copying.IsCopyRow ((Copying.mapStates R f) (Copying.labelCoefficients l))
  exact (Copying.isGroupLikeElem_iff_isCopyRow _).mp
    (IsGroupLikeElem.map (Copying.mapStates R f)
      ((Copying.isGroupLikeElem_iff_isCopyRow _).mpr
        (Copying.isCopyRow_labelCoefficients l)))

/-- At a prime, the relabeled coefficient is nonvanishing exactly at the
image of the original locally constant label. -/
private theorem mem_basicOpen_relabel {X Y : Type u} (f : X → Y)
    (l : LocallyConstant (Spec (CommRingCat.of R)) X) (y : Y) (p : PrimeSpectrum R) :
    p ∈ PrimeSpectrum.basicOpen
      ((Finsupp.lmapDomain R R f (Copying.labelCoefficients l)) y) ↔ f (l p) = y := by
  rw [lmapDomain_coeff_sum]
  have hp := Copying.mem_basicOpen_row_sum
    (⟨Copying.labelCoefficients l, Copying.isCopyRow_labelCoefficients l⟩)
    (fun x => if f x = y then (1 : R) else 0) p
  have hl : Copying.labelOfRow
      (⟨Copying.labelCoefficients l, Copying.isCopyRow_labelCoefficients l⟩) = l :=
    (Copying.affineLabelsRowsEquiv (R := R) (Y := X)).left_inv l
  rw [hl] at hp
  refine hp.trans ?_
  by_cases h : f (l p) = y <;> simp [h]

/-- Label coefficients commute with every map of label sets. No
finiteness, injectivity or surjectivity assumption on those sets is used. -/
theorem labelCoefficients_map {X Y : Type u} (f : X → Y)
    (l : LocallyConstant (Spec (CommRingCat.of R)) X) :
    Finsupp.lmapDomain R R f (Copying.labelCoefficients l) =
      Copying.labelCoefficients (LocallyConstant.map f l) := by
  ext y
  apply Copying.idempotent_eq_of_basicOpen_iff
    ((isCopyRow_relabel f l).1 y) (Copying.labelIdempotent (LocallyConstant.map f l) y).property
  intro p
  exact (mem_basicOpen_relabel f l y p).trans
    (Copying.mem_basicOpen_labelIdempotent (LocallyConstant.map f l) y p).symm

end Relabel

/-- A finite tuple of locally constant inputs is locally constant. The
single finite intersection concerns the input slots, not the label sets. -/
def tupleLC {S : Type u} [TopologicalSpace S] {ι : Type v} [Fintype ι]
    {X : ι → Type w} (l : ∀ i, LocallyConstant S (X i)) : LocallyConstant S (∀ i, X i) :=
  ⟨fun p i => l i p, (IsLocallyConstant.iff_eventually_eq _).mpr (fun p => by
    filter_upwards [Filter.eventually_all.mpr (fun i => (l i).isLocallyConstant.eventually_eq p)] with q hq
    exact funext hq)⟩

/-- The tuple retains the original pointwise labels in every slot. -/
@[simp] theorem tupleLC_apply {S : Type u} [TopologicalSpace S] {ι : Type v} [Fintype ι]
    {X : ι → Type w} (l : ∀ i, LocallyConstant S (X i)) (p : S) :
    tupleLC l p = fun i => l i p := rfl

section TupleCoefficients
variable {R : Type u} [CommRing R]

/-- The existing common-refinement partition proves idempotence of every
coefficient product, including tuples outside the individual supports. -/
private theorem tupleCoefficient_idempotent {ι : Type v} [Fintype ι] {X : ι → Type u}
    (l : ∀ i, LocallyConstant (Spec (CommRingCat.of R)) (X i)) (γ : ∀ i, X i) :
    IsIdempotentElem (∏ i, Copying.labelCoefficients (l i) (γ i)) := by
  by_cases h : ∀ i, γ i ∈ (Copying.labelCoefficients (l i)).support
  · let j : CopyingTuplePartition.Index (fun i => Copying.labelCoefficients (l i)) :=
      fun i => ⟨γ i, h i⟩
    exact (CopyingTuplePartition.complete_orthogonal_idempotents
      (fun i => Copying.labelCoefficients (l i))
      (fun i => Copying.isCopyRow_labelCoefficients (l i))).idem j
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hz : Copying.labelCoefficients (l i) (γ i) = 0 :=
      by simpa only [Finsupp.mem_support_iff, not_not] using hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz]
    exact IsIdempotentElem.zero

/-- Nonvanishing of a finite product at a prime is nonvanishing of every
factor, also for the empty input family. -/
private theorem mem_basicOpen_prod {ι : Type v} [Fintype ι]
    (a : ι → R) (p : PrimeSpectrum R) :
    p ∈ PrimeSpectrum.basicOpen (∏ i, a i) ↔ ∀ i, p ∈ PrimeSpectrum.basicOpen (a i) := by
  letI := p.isPrime
  simp only [PrimeSpectrum.mem_basicOpen, Ideal.IsPrime.prod_mem_iff,
    Finset.mem_univ, true_and, not_exists]

end TupleCoefficients

/-- The coefficient of a finite tuple is the product of its original
label coefficients. The individual label types remain arbitrary. -/
theorem labelCoefficients_tupleLC {R : Type (max u v)} [CommRing R]
    {ι : Type v} [Fintype ι] {X : ι → Type (max u v)}
    (l : ∀ i, LocallyConstant (Spec (CommRingCat.of R)) (X i)) (γ : ∀ i, X i) :
    Copying.labelCoefficients (tupleLC l) γ = ∏ i, Copying.labelCoefficients (l i) (γ i) := by
  apply Copying.idempotent_eq_of_basicOpen_iff
    (Copying.labelIdempotent (tupleLC l) γ).property (tupleCoefficient_idempotent l γ)
  intro p
  rw [mem_basicOpen_prod]
  simp only [Copying.labelCoefficients_apply, Copying.mem_basicOpen_labelIdempotent,
    tupleLC_apply, funext_iff]

end
end SHIGURE.StackQuantities.CopyingLabelTransport
