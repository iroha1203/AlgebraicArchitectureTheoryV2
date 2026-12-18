import Formal.SHIGURE.Part4.DeformationsObstructions.MultiRepresentative

/-! # The specified residual and lower-order point in Theorem 12.16 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra SquareZero
variable {k A B ι : Type u} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra A k] [IsScalarTower k A k] [Algebra k B]
  {L : TopLine k B}
namespace Based
variable (y : Based L A) (S : Generators k A ι)

open MvPolynomial
variable (g : ι → B)

omit [IsScalarTower k A k] in
/-- The representative computed on any ambient lift defines the specified
class in O. No choice of generators or of scalar lift is fixed in advance. -/
theorem representative_class (h : ∀ i, y.point (S.val i) = L.project (g i)) :
    classOf S (y.representative S g h) = y.specified S := by
  letI := y.point.toAlgebra
  rw [specified_eq,atPoint_eq S y.point L.project L.onto (y.morphism S g h)]
  rfl

/-- Lower coordinates satisfying the laws modulo the top monomial
determine an actual point with the prescribed scalar reduction. -/
theorem exists_point (L : TopLine k B)
    (e : ∀ i, L.constant (g i) = center S i)
    (r : ∀ x : S.toExtension.ker, ∃ t, L.line t = aeval g x.val) :
    ∃ y : Based L A, ∀ i, y.point (S.val i) = L.project (g i) := by
  have eq : aeval (R := k) (fun i => L.project (g i)) = L.project.comp (aeval g) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
  have van : ∀ x : S.toExtension.ker, aeval (fun i => L.project (g i)) x.val = 0 := by
    intro x
    rw [eq,AlgHom.comp_apply,← RingHom.mem_ker,L.kernel,L.mem]
    exact r x
  obtain ⟨f,hf⟩ := (point_iff S _).mpr van
  have a : L.base.comp f = IsScalarTower.toAlgHom k A k := by
    apply point_ext S
    intro i
    rw [AlgHom.comp_apply,hf,L.base_project,e]
    rfl
  exact ⟨⟨f,fun x => DFunLike.congr_fun a x⟩,hf⟩

end Based

end SHIGURE.Mixed
