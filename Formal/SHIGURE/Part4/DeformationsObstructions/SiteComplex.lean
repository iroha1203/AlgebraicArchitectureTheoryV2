import Formal.SHIGURE.Part4.DeformationsObstructions.SiteSquare
import Formal.SHIGURE.Part4.Ariadne.CompareLowData

/-! # Ordered Čech cohomology in the standard category of complexes -/

noncomputable section
namespace SHIGURE.SiteCech
open CategoryTheory
universe u v w t
variable {C : Type u} [Category.{v} C] {W : C} {I : Type w} (U : I → Over W)
  {n m l : ℕ}
open Opposite
variable {U} (N : Nerve U) (M : Cᵒᵖ ⥤ Ab.{t})

open Ariadne.Recovery

/-- The full ordered Čech complex on the chosen products of Section 12.7. -/
def complex : CochainComplex Ab.{max w t} ℕ :=
  CochainComplex.of (fun i => AddCommGrpCat.of (Cochains N M i))
    (fun i => AddCommGrpCat.ofHom (delta N M i))
    (fun _ => AddCommGrpCat.hom_ext (AddMonoidHom.ext (square N M)))

/-- Consecutive differentials evaluate to the alternating formula. -/
theorem complex_d (i : ℕ) : (complex N M).d i (i+1) = AddCommGrpCat.ofHom (delta N M i) :=
  CochainComplex.of_d _ _ _ i

/-- The actual cohomology group of the ordered complex. -/
abbrev H (i : ℕ) := (complex N M).homology i

/-- Read closed cochains as elements of the kernel of the native differential. -/
def cycles (i : ℕ) : (delta N M i).ker ≃+ Cocycles (complex N M) i where
  toFun x := ⟨x.val, by unfold Cocycles; rw [complex_d]; exact x.property⟩
  invFun x := ⟨x.val, by
    have h := x.property
    change (complex N M).d i (i+1) x.val = 0 at h
    rw [complex_d] at h
    exact h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- This identification does not change the underlying family of sections. -/
theorem cycles_val (i : ℕ) (x : (delta N M i).ker) : (cycles N M i x).val = x.val := rfl

/-- Taking the cohomology class of a closed cochain. -/
def classOf (i : ℕ) : (delta N M i).ker →+ H N M i :=
  (project (complex N M) i).comp (cycles N M i).toAddMonoidHom

/-- Every class has a closed representative in the displayed coordinates. -/
theorem classOf_surjective (i : ℕ) : Function.Surjective (classOf N M i) :=
  (project_onto _ _).comp (cycles N M i).surjective

/-- In Section 12.7, testing a positive-degree class only requires the previous differential. -/
theorem classOf_zero (x : (delta N M (n+1)).ker) :
    classOf N M (n+1) x = 0 ↔ ∃ y, delta N M n y = x.val := by
  change project (complex N M) _ (cycles N M _ x) = 0 ↔ _
  rw [project_zero _ _ n rfl, cycles_val, complex_d]
  rfl

/-- In degree zero the representative is also unique. -/
def zeroEquiv : (delta N M 0).ker ≃+ H N M 0 :=
  AddEquiv.ofBijective (classOf N M 0)
    ⟨(project_injective _).comp (cycles N M 0).injective,classOf_surjective N M 0⟩

end SHIGURE.SiteCech
