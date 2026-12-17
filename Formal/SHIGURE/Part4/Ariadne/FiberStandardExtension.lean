import Formal.SHIGURE.Part4.Ariadne.FiberConeComplex
import Mathlib.Algebra.Homology.Embedding.Extend

/-! # Removing the extension by zero in Theorem 11.21 -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery.Cone
open CategoryTheory CochainComplex
universe u

variable {C D : CochainComplex Ab.{u} ℕ}

/-- Extend a cochain complex by zero in all negative degrees. -/
abbrev extended (C : CochainComplex Ab.{u} ℕ) := C.extend ComplexShape.embeddingUpNat

/-- In the original range there is a canonical identification with the old term. -/
def readN (C : CochainComplex Ab.{u} ℕ) (n : ℕ) :
    (extended C).X (.ofNat n) ≃+ C.X n :=
  (C.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).addCommGroupIsoToAddEquiv

/-- The identification intertwines the two consecutive differentials. -/
theorem readN_d (n : ℕ) (x : (extended C).X (.ofNat n)) :
    readN C (n+1) ((extended C).d (.ofNat n) (.ofNat (n+1)) x) =
      C.d n (n+1) (readN C n x) := by
  rw [show (extended C).d (.ofNat n) (.ofNat (n+1)) = _ from
    C.extend_d_eq ComplexShape.embeddingUpNat (i := n) (j := n+1) rfl rfl]
  exact (readN C (n+1)).apply_symm_apply _

/-- The same identification reads the extended comparison as the original one. -/
theorem readN_map (F : C ⟶ D) (n : ℕ) (x : (extended C).X (.ofNat n)) :
    readN D n ((HomologicalComplex.extendMap F ComplexShape.embeddingUpNat).f (.ofNat n) x) =
      F.f n (readN C n x) := by
  rw [HomologicalComplex.extendMap_f F ComplexShape.embeddingUpNat (i := n) (i' := .ofNat n) rfl]
  exact (readN D n).apply_symm_apply _

/-- Every component in negative degree of an extended complex is zero. -/
theorem negative (C : CochainComplex Ab.{u} ℕ) (n : ℕ) (x : (extended C).X (.negSucc n)) :
    x = 0 := by
  have h := C.isZero_extend_X ComplexShape.embeddingUpNat (.negSucc n)
    (fun i => by change Int.ofNat i ≠ Int.negSucc n; simp)
  exact ConcreteCategory.congr_hom (h.eq_of_src (𝟙 _) (0 : _ ⟶ (extended C).X (.negSucc n))) x

end SHIGURE.Ariadne.Recovery.Cone
