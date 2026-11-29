import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityCore

/-! # Forward affine formulas for original quantity generators

The original written quotient projection is compared to the actual sheaf
cokernel projection and then to the actual quantity coproduct inclusion.
These formulas do not request a new cokernel-isomorphism certificate.
-/

noncomputable section

namespace SHIGURE.StackQuantities.ResidualComparisons

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pseudofunctor Opposite SchemeDescent
open scoped TensorProduct Classical

universe u

section AbstractCokernel

variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasCokernels C]
  {R : CommRingCat.{u}} (G : C ⥤ ModuleCat.{u} R) [G.PreservesZeroMorphisms]
  {P₁ P₀ : ModuleCat.{u} R} {M₁ M₀ : C}
  (f : P₁ ⟶ P₀) (d : M₁ ⟶ M₀)
  (e₁ : P₁ ≅ G.obj M₁) (e₀ : P₀ ≅ G.obj M₀)
  (comm : f ≫ e₀.hom = e₁.hom ≫ G.map d)

/-- The abstract forward affine quotient comparison keeps the original
projection. No preservation-of-cokernels isomorphism is a premise. -/
private theorem affineCokernelForward_π :
    ModuleCat.ofHom f.hom.range.mkQ ≫
      (ModuleCat.cokernelIsoRangeQuotient f).inv ≫
        (cokernel.mapIso f (G.map d) e₁ e₀ comm).hom ≫ cokernelComparison d G =
      e₀.hom ≫ G.map (cokernel.π d) := by
  calc
    _ = cokernel.π f ≫ (cokernel.mapIso f (G.map d) e₁ e₀ comm).hom ≫
        cokernelComparison d G := by
      rw [← Category.assoc, ModuleCat.range_mkQ_cokernelIsoRangeQuotient_inv]
    _ = e₀.hom ≫ (cokernel.π (G.map d) ≫ cokernelComparison d G) := by
      simp only [cokernel.mapIso_hom, cokernel.map, cokernel.π_desc_assoc, Category.assoc]
    _ = _ := by rw [π_comp_cokernelComparison]

end AbstractCokernel

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k}

/-- The affine quantity-type comparison identifies the original written
quotient projection with the actual sheaf cokernel projection on sections. -/
theorem quantityTypeAffineIso_π (admissible : B.HasAdmissibleCarriers)
    (T : CoGrothendieck F) (c : CommonSplittingChart B T) (U : T.base.affineOpens)
    (p : QuantityType k B.ModuleSort B.SetSort B.linearSignature) :
    letI := B.affineAlgebra T U
    let G := SheafOfModules.evaluation T.base.ringCatSheaf (op U.1)
    let f := ModuleCat.ofHom (p.differential.eval (B.affineOperations admissible T c U))
    let d := B.sheafLinearExpression T c.carriers_locallySplit p.differential
    ModuleCat.ofHom f.hom.range.mkQ ≫ (B.quantityTypeAffineIso admissible T c U p).hom =
      (B.affineTypeEquiv admissible T c U p.generators).toModuleIso.hom ≫
        G.map (cokernel.π d) := by
  letI := B.affineAlgebra T U
  let G := SheafOfModules.evaluation T.base.ringCatSheaf (op U.1)
  letI : G.PreservesZeroMorphisms := { map_zero := by intro M N; rfl }
  let d := B.sheafLinearExpression T c.carriers_locallySplit p.differential
  let f := ModuleCat.ofHom (p.differential.eval (B.affineOperations admissible T c U))
  let e₁ := (B.affineTypeEquiv admissible T c U p.relations).toModuleIso
  let e₀ := (B.affineTypeEquiv admissible T c U p.generators).toModuleIso
  have comm : f ≫ e₀.hom = e₁.hom ≫ G.map d := by
    ext x
    exact (LinearMap.congr_fun
      (B.sheafLinearExpression_affine admissible T c U p.differential) x).symm
  change ModuleCat.ofHom f.hom.range.mkQ ≫
      (ModuleCat.cokernelIsoRangeQuotient f).inv ≫
        (cokernel.mapIso f (G.map d) e₁ e₀ comm).hom ≫ cokernelComparison d G =
      e₀.hom ≫ G.map (cokernel.π d)
  exact affineCokernelForward_π G f d e₁ e₀ comm

/-- The pointwise forward quotient formula retains every original typed
generator and its actual image in the sheaf cokernel. -/
theorem quantityTypeAffineIso_mkQ (admissible : B.HasAdmissibleCarriers)
    (T : CoGrothendieck F) (c : CommonSplittingChart B T) (U : T.base.affineOpens)
    (p : QuantityType k B.ModuleSort B.SetSort B.linearSignature) :
    letI := B.affineAlgebra T U
    ∀ x : p.generators.interpret (B.affineCarriers T c U),
      (B.quantityTypeAffineIso admissible T c U p).hom
        ((p.differential.eval (B.affineOperations admissible T c U)).range.mkQ x) =
      ((cokernel.π (B.sheafLinearExpression T c.carriers_locallySplit p.differential)).val.app
        (op U.1)) (B.affineTypeEquiv admissible T c U p.generators x) := by
  letI := B.affineAlgebra T U
  intro x
  exact congrArg (fun m => m x) (quantityTypeAffineIso_π admissible T c U p)

variable (P : StackQuantityProblem B) (valid : P.Valid)
  (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The total quantity-module affine comparison sends each original
quantity application through its actual typed cokernel and coproduct
inclusion. This is the generator formula needed by residual transport. -/
theorem quantitySheafAffineEquiv_quantityGenerator
    (T : CoGrothendieck F) (c : CommonSplittingChart B T) (U : T.base.affineOpens)
    (q : P.quantities.Quantity) :
    letI := B.affineAlgebra T U
    ∀ x : (P.quantities.type q).generators.interpret (B.affineCarriers T c U),
      P.quantitySheafAffineEquiv valid atlas hA T c U
        (quantityGenerator (B.affineOperations valid.1 T c U) P.quantities q x) =
      (Sigma.ι (fun j => originalQuantityTypeSheaf B (P.quantities.type j) T
          c.carriers_locallySplit) q).val.app (op U.1)
        (((cokernel.π (B.sheafLinearExpression T c.carriers_locallySplit
          (P.quantities.type q).differential)).val.app (op U.1))
            (B.affineTypeEquiv valid.1 T c U (P.quantities.type q).generators x)) := by
  letI := B.affineAlgebra T U
  intro x
  let D := fun j => originalQuantityTypeSheaf B (P.quantities.type j) T c.carriers_locallySplit
  let qc : ∀ j, IsQuasiCoherentModule (D j) := fun j =>
    originalQuantityTypeSheaf_quasiCoherent B (P.quantities.type j) T c.carriers_locallySplit
      (fun s => (valid.1.1 s).1 T)
  change (MinimalScheme.coproductAffineSectionsEquiv U D qc).symm
      ((DFinsupp.mapRange.linearEquiv (fun j =>
        (B.quantityTypeAffineIso valid.1 T c U (P.quantities.type j)).toLinearEquiv))
          (DFinsupp.single q
            (((P.quantities.type q).differential.eval
              (B.affineOperations valid.1 T c U)).range.mkQ x))) = _
  rw [DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_single]
  change (MinimalScheme.coproductAffineSectionsEquiv U D qc).symm
    (DirectSum.lof Γ(T.base, U.1) P.quantities.Quantity
      (fun j => (D j).val.obj (op U.1)) q
      ((B.quantityTypeAffineIso valid.1 T c U (P.quantities.type q)).hom
        (((P.quantities.type q).differential.eval
          (B.affineOperations valid.1 T c U)).range.mkQ x))) = _
  rw [MinimalScheme.coproductAffineSectionsEquiv_symm_lof U D qc]
  rw [quantityTypeAffineIso_mkQ]

end SHIGURE.StackQuantities.ResidualComparisons
