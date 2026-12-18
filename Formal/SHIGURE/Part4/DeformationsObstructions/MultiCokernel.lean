import Formal.SHIGURE.Part4.DeformationsObstructions.MultiSpace
import Formal.SHIGURE.Part4.HomologicalFoundations.LowExtQuotient

/-! # The obstruction quotient in Setting 12.15 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] (S : Generators k A ι)

omit [IsScalarTower k A k] in
/-- The coordinate change on the source leaves the image unchanged. -/
theorem same_range : LinearMap.range (jacobian S) =
    LinearMap.range (Conormal.dual S.toExtension k) := by
  rw [jacobian_eq,LinearMap.range_comp,LinearEquiv.range,Submodule.map_top]

/-- The quotient by J agrees with the obstruction group of Theorem 12.2. -/
def comparison : Obstruction S ≃ₗ[A] Conormal.Obstruction S.toExtension k :=
  Submodule.quotEquivOfEq _ _ (same_range S)

/-- The projection to the cokernel in the coordinate presentation. -/
def classOf : Functional S →ₗ[A] Obstruction S :=
  (LinearMap.range (jacobian S)).mkQ

omit [IsScalarTower k A k] in
/-- The equivalence preserves the representative on the conormal module. -/
theorem comparison_apply (f : Functional S) :
    comparison S (classOf S f) = Conormal.obstruction S.toExtension k f := rfl

/-- The full first Ext formula of Lemma C.1, evaluated on the chosen point. -/
def extOne : Obstruction S ≃+
    Cotangent.extGroup (CommAlgCat.of k A) (ModuleCat.of A k) 1 :=
  (comparison S).toAddEquiv.trans
    (Cotangent.toExtOne (CommAlgCat.of k A) (ModuleCat.of A k) S)

end SHIGURE.Mixed
