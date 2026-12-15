import Formal.SHIGURE.Part4.HomologicalFoundations.GridSingle
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-! # Comparing finite diagonals to mathlib coproducts in each degree (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Grid
open CategoryTheory
universe u
variable {R : Type u} [CommRing R] (K : Grid R)
local notation "c" => ComplexShape.down ℕ
local notation "std" => HomologicalComplex₂.total K c

/-- The linear inclusion of one coordinate into its diagonal. -/
def singleLinear {i j n : ℕ} (e : i + j = n) : K.cell i j →ₗ[R] K.diagonal n where
  toFun := K.single e
  map_add' x y := by
    apply Subtype.ext
    funext p q
    change (K.single e (x+y)).val p q = (K.single e x).val p q + (K.single e y).val p q
    by_cases h : p = i ∧ q = j
    · obtain ⟨rfl, rfl⟩ := h
      rw [single_same, single_same, single_same]
    · simp only [single_other K e _ (not_and_or.mp h), add_zero]
  map_smul' a x := by
    apply Subtype.ext
    funext p q
    change (K.single e (a • x)).val p q = a • (K.single e x).val p q
    by_cases h : p = i ∧ q = j
    · obtain ⟨rfl, rfl⟩ := h
      rw [single_same, single_same]
    · simp only [single_other K e _ (not_and_or.mp h), smul_zero]

/-- The map out of the standard coproduct induced by all coordinate inclusions. -/
def compare (n : ℕ) : (std).X n ⟶ K.total.X n :=
  HomologicalComplex₂.totalDesc K (c₁₂ := c)
    (fun i j e => ModuleCat.ofHom (K.singleLinear (i := i) (j := j) (n := n) e))

/-- The standard inclusion is sent to the corresponding single-coordinate chain. -/
theorem ι_compare {i j n : ℕ} (e : i+j = n) (x : K.cell i j) :
    K.compare n (HomologicalComplex₂.ιTotal K c i j n e x) = K.single e x := by
  rw [← ModuleCat.comp_apply, compare, HomologicalComplex₂.ι_totalDesc]
  rfl

/-- Sum the coordinates along the finite diagonal in the standard total complex. -/
def collect (n : ℕ) : K.total.X n ⟶ (std).X n :=
  ModuleCat.ofHom {
    toFun := fun x : K.diagonal n => ∑ p ∈ Finset.range (n+1),
      HomologicalComplex₂.ιTotalOrZero K c p (n-p) n (x.val p (n-p))
    map_add' := by
      intro x y
      simp only [Submodule.coe_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
    map_smul' := by
      intro a x
      simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, map_smul, RingHom.id_apply,
        Finset.smul_sum] }

/-- Coordinates of the finite sum back to the coproduct. -/
theorem collect_apply (n : ℕ) (x : K.diagonal n) :
    K.collect n x = ∑ p ∈ Finset.range (n+1),
      HomologicalComplex₂.ιTotalOrZero K c p (n-p) n (x.val p (n-p)) := rfl

/-- A single coordinate contributes exactly one term to the sum. -/
theorem collect_single {i j n : ℕ} (e : i+j = n) (x : K.cell i j) :
    K.collect n (K.single e x) = HomologicalComplex₂.ιTotal K c i j n e x := by
  rw [collect_apply, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
  · rw [show n-i = j by omega, single_same, HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ e]
  · intro p _ h
    rw [single_other K e x (Or.inl h)]
    exact map_zero (HomologicalComplex₂.ιTotalOrZero K c p (n-p) n).hom

/-- Linear evaluation on any coordinate of a diagonal. -/
def coordinate (n i j : ℕ) : K.diagonal n →ₗ[R] K.cell i j where
  toFun x := x.val i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Every on-diagonal position of the reconstructed chain is its original entry. -/
theorem collect_compare_apply (n : ℕ) (x : K.diagonal n) :
    K.compare n (K.collect n x) = x := by
  apply Subtype.ext
  funext i j
  by_cases e : i+j = n
  · change K.coordinate n i j ((K.compare n).hom (K.collect n x)) = _
    rw [collect_apply, map_sum, map_sum, Finset.sum_eq_single_of_mem i
      (Finset.mem_range.mpr (by omega))]
    · rw [show n-i = j by omega, HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ e]
      exact (congrArg (K.coordinate n i j) (ι_compare K e _)).trans (single_same K e _)
    · intro p hp h
      have eq : p+(n-p) = n := by have := Finset.mem_range.mp hp; omega
      rw [HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ eq]
      exact (congrArg (K.coordinate n i j) (ι_compare K eq _)).trans
        (single_other K eq _ (Or.inl (Ne.symm h)))
  · exact ((show K.diagonal n from K.compare n (K.collect n x)).property i j e).trans
      (x.property i j e).symm

/-- Degreewise comparison with the standard coproduct model. -/
def compareIso (n : ℕ) : (std).X n ≅ K.total.X n where
  hom := K.compare n
  inv := K.collect n
  hom_inv_id := by
    apply HomologicalComplex₂.total.hom_ext c
    intro i j e
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (congrArg (K.collect n) (ι_compare K e x)).trans (collect_single K e x)
  inv_hom_id := ModuleCat.hom_ext (LinearMap.ext (collect_compare_apply K n))

end SHIGURE.Transitivity.Grid
