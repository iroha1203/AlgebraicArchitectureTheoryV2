import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffSquare
import Formal.SHIGURE.Part4.Ariadne.CompareLowData

/-! # Ordered Čech cohomology in the standard category of complexes -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite
universe u v w t
variable {I : Type u} [LinearOrder I] {X : Type v} (U : I → Set X)
variable {U} (M : Coeff.{u,v,w} U) {n : ℕ}

open Ariadne.Recovery

/-- The full ordered Čech complex on the chosen inclusion diagram. -/
def complex : CochainComplex Ab.{max u w} ℕ :=
  CochainComplex.of (fun i => AddCommGrpCat.of (Cochains M i))
    (fun i => AddCommGrpCat.ofHom (delta M i))
    (fun _ => AddCommGrpCat.hom_ext (AddMonoidHom.ext (twice M)))

/-- Consecutive differentials evaluate to the alternating formula. -/
theorem complex_d (i : ℕ) : (complex M).d i (i+1) = AddCommGrpCat.ofHom (delta M i) :=
  CochainComplex.of_d _ _ _ i

/-- The actual cohomology group of the ordered complex. -/
abbrev H (i : ℕ) := (complex M).homology i

/-- Read closed cochains as elements of the kernel of the native differential. -/
def cycles (i : ℕ) : (delta M i).ker ≃+ Cocycles (complex M) i where
  toFun x := ⟨x.val, by unfold Cocycles; rw [complex_d]; exact x.property⟩
  invFun x := ⟨x.val, by
    have h := x.property
    change (complex M).d i (i+1) x.val = 0 at h
    rw [complex_d] at h
    exact h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- This identification does not change the underlying family of sections. -/
theorem cycles_val (i : ℕ) (x : (delta M i).ker) : (cycles M i x).val = x.val := rfl

/-- Taking the cohomology class of a closed cochain. -/
def classOf (i : ℕ) : (delta M i).ker →+ H M i :=
  (project (complex M) i).comp (cycles M i).toAddMonoidHom

/-- Every class has a closed representative in the displayed coordinates. -/
theorem classOf_surjective (i : ℕ) : Function.Surjective (classOf M i) :=
  (project_onto _ _).comp (cycles M i).surjective

/-- A positive-degree class vanishes exactly for a coboundary. -/
theorem classOf_zero (x : (delta M (n+1)).ker) :
    classOf M (n+1) x = 0 ↔ ∃ y, delta M n y = x.val := by
  change project (complex M) _ (cycles M _ x) = 0 ↔ _
  rw [project_zero _ _ n rfl, cycles_val, complex_d]
  rfl

end SHIGURE.Cech
