import Formal.SHIGURE.Part4.DeformationsObstructions.TotalExact

/-! # Testing the augmentation on a nontrivial alternating row -/

noncomputable section
namespace SHIGURE.Totalization
open CategoryTheory
universe w

namespace Test

/-- Horizontal differential of the alternating row with identity in odd degrees. -/
def horizontal (p : ℕ) : ℤ →+ ℤ := if p % 2 = 0 then 0 else AddMonoidHom.id _

/-- A nontrivial group at every bidegree, with zero vertical maps. -/
def stripes : Grid.{0} where
  X _ _ := AddCommGrpCat.of ℤ
  h p _ := horizontal p
  v _ _ := 0
  hh p _ x := by
    change horizontal (p+1) (horizontal p x) = 0
    by_cases e : p % 2 = 0
    · simp [horizontal,e]
    · simp [horizontal,show (p+1) % 2 = 0 by omega]
  vv _ _ _ := rfl
  hv p q x := map_zero (horizontal p)

/-- One integer in every internal degree. -/
def internal : CochainComplex Ab.{0} ℕ :=
  CochainComplex.of (fun _ => AddCommGrpCat.of ℤ) (fun _ => 0) (by simp)

/-- Any endomorphism defines an augmentation here. -/
def augment (f : ℤ →+ ℤ) : Augmentation stripes internal where
  restrict _ := f
  closed _ _ := rfl
  natural q a := by
    change (0 : ℤ) = f (internal.d q (q+1) a)
    unfold internal
    rw [CochainComplex.of_d]
    exact (map_zero f).symm

/-- Identity restriction gives an exact augmented row in every degree. -/
theorem good : (augment (AddMonoidHom.id _)).Exact where
  injective _ := Function.injective_id
  glue _ x _ := ⟨x,rfl⟩
  positive n q x h := by
    change horizontal (n+1) x = 0 at h
    change ∃ b : ℤ, horizontal n b = x
    by_cases e : n % 2 = 0
    · have hz : (x : ℤ) = 0 := by
        simpa [horizontal,show (n+1) % 2 ≠ 0 by omega] using h
      exact ⟨0,(map_zero _).trans hz.symm⟩
    · exact ⟨x,by simp [horizontal,e]⟩

/-- A zero restriction fails injectivity even on the identical grid. -/
theorem bad : ¬ (augment 0).Exact :=
  fun h => (one_ne_zero : (1 : ℤ) ≠ 0) (h.injective 0 (a₁ := (1 : ℤ)) (a₂ := (0 : ℤ)) rfl)

end Test

end SHIGURE.Totalization
