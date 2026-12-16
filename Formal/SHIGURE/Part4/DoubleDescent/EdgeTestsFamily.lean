import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsStep
import Formal.SHIGURE.Part4.DoubleDescent.ExchangeCubeResidual
import Formal.SHIGURE.Part4.DoubleDescent.ManyAxesTransport

/-! # All the remaining equations after one direction in Theorem 10.6

## Implementation notes

The remaining axes share one chart comparison. Each has its own
overlap, diagonal and triple categories. The exchanges on the top
and side of every cube are the underlying changes of the given
restriction functors. The other two faces use the common refinement.
-/

noncomputable section
namespace SHIGURE.Transition.Face
open CategoryTheory
universe w u v a b c d e f g h l m o n y x r₁ r₂ r₃ r₄ s₁ s₂ s₃ s₄
variable {C : Type u} [Category.{v} C] {D : Type a} [Category.{b} D]
  {p q : C ⥤ D} {I : Type w} {E : I → Type c} [∀ i, Category.{d} (E i)]
  {H : I → Type e} [∀ i, Category.{f} (H i)] {r s : ∀ i, C ⥤ E i}
  (B : ∀ i, Face p q (r i) (s i) (H i))
  {A : Type g} [Category.{h} A] {J : I → Type l} [∀ i, Category.{m} (J i)]
  {P : ObjectProperty (Data p q)} (F : A ⥤ P.FullSubcategory)
  (G : ∀ i, J i ⥤ Data (B i).p' (B i).q')
  {t z : ∀ i, A ⥤ J i}
  (L : ∀ i, Change (t i) (z i) (P.ι ⋙ (B i).left.apply) (P.ι ⋙ (B i).right.apply) F (G i))
  {U : I → Type r₁} [∀ i, Category.{r₂} (U i)] {T : I → Type r₃} [∀ i, Category.{r₄} (T i)]
  {U' : I → Type s₁} [∀ i, Category.{s₂} (U' i)] {T' : I → Type s₃} [∀ i, Category.{s₄} (T' i)]
  (V : ∀ i, Tests (t i) (z i) (U i) (T i)) (W : ∀ i, Tests (r i) (s i) (U' i) (T' i))
  {M : ∀ i j : I, i ≠ j → Type o} [∀ i j ne, Category.{n} (M i j ne)]
  {N : ∀ i j : I, i ≠ j → Type y} [∀ i j ne, Category.{x} (N i j ne)]
  (K : ∀ i j ne, Face (t i) (z i) (t j) (z j) (M i j ne))
  (Q : ∀ i j ne, Face (r i) (s i) (r j) (s j) (N i j ne))
  {D₁ : ∀ i, U i ⥤ U' i} [∀ i, (D₁ i).Faithful]
  {D₂ : ∀ i, T i ⥤ T' i} [∀ i, (D₂ i).Faithful]
  {D₃ : ∀ i j ne, M i j ne ⥤ N i j ne} [∀ i j ne, (D₃ i j ne).Faithful]
  (single : ∀ i, Tests.Exchange ((B i).grid.underlyingChange (L i))
    (V i) (W i) (D₁ i) (D₂ i))
  (pair : ∀ i j ne, Cube (K i j ne).grid (Q i j ne).grid (F ⋙ P.ι ⋙ forget p q)
    (G i ⋙ forget _ _) (G j ⋙ forget _ _) (D₃ i j ne))
  (top : ∀ i j ne, (pair i j ne).top = (B i).grid.underlyingChange (L i))
  (side : ∀ i j ne, (pair i j ne).side = (B j).grid.underlyingChange (L j))

include single top side in
/-- Compatibility with unit, composition and three-direction exchanges
detects all residual equations on the same restricted family. -/
theorem residual_iff (X : Residual.Raw t z) :
    Residual.valid (fun i => (V i).valid) K X ↔
      (combine B).remaining P (Residual.valid (fun i => (W i).valid) Q)
        ((simultaneous B F G L).move X) := by
  apply and_congr
  · exact forall_congr' fun i => (single i).detect ((Residual.component t z i).obj X)
  · exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun ne =>
      read_mixed B F G L (K i j ne) (Q i j ne) (pair i j ne) (top i j ne) (side i j ne) X

/-- Add the chosen direction to the residual data, retaining the specified
comparison at every overlap. -/
def addAxis :
    (Residual.valid (fun i => (V i).valid) K).FullSubcategory ⥤
      (combine B).Checked P (Residual.valid (fun i => (W i).valid) Q) :=
  TensorLaws.restrict (simultaneous B F G L).apply _ _
    (residual_iff B F G L V W K Q single pair top side) ⋙
      ((combine B).first P (Residual.valid (fun i => (W i).valid) Q)).inverse

/-- One induction step on all objects and all compatible maps, using only
single-direction descent and the specified coherent comparisons. -/
theorem addAxis_equiv (hf : F.IsEquivalence) (hg : ∀ i, (G i).Full ∧ (G i).Faithful) :
    (addAxis B F G L V W K Q single pair top side).IsEquivalence := by
  obtain ⟨full, faithful⟩ := Family.overlap_fullyFaithful _ _ G hg
  letI := (simultaneous B F G L).checked _ _
    (residual_iff B F G L V W K Q single pair top side)
    (fun e => Residual.transport _ Q (fun i => (W i).transport)
      (((combine B).readFunctor P).mapIso e))
  unfold addAxis
  infer_instance

end SHIGURE.Transition.Face
