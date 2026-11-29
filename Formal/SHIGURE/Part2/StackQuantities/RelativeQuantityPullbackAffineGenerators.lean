import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityAffineGenerators
import Formal.SHIGURE.Part2.Schemes.AffinePullbackSectionsMonoidal

/-! # Actual affine pullback of original quantity generators

The native quantity transition is evaluated on the original affine generator
through its actual cokernel projection and coproduct inclusion. Ordinary
module diagrams are proved before substituting the original quantity data.
-/

noncomputable section
namespace SHIGURE.StackQuantities.ResidualComparisons
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pseudofunctor Opposite SchemeDescent
universe u

/-- Composition on sections is fixed for arbitrary module objects. -/
private theorem moduleComp_apply {X : Scheme.{u}} {M N P : X.Modules}
    (a : M ⟶ N) (b : N ⟶ P) (W : X.Opens) (x : M.val.obj (op W)) :
    (a ≫ b).val.app (op W) x = b.val.app (op W) (a.val.app (op W) x) := rfl

/-- The native coproduct map sends an included section through its original
component map. Both families are arbitrary module objects. -/
private theorem coproductMap_ι_apply {X : Scheme.{u}} {ι : Type u}
    (D D' : ι → X.Modules) (τ : ∀ i, D i ⟶ D' i) (q : ι)
    (W : X.Opens) (x : (D q).val.obj (op W)) :
    (Limits.Sigma.map τ).val.app (op W) ((Sigma.ι D q).val.app (op W) x) =
      (Sigma.ι D' q).val.app (op W) ((τ q).val.app (op W) x) := by
  exact congrArg (fun m : D q ⟶ ∐ D' => m.val.app (op W) x) (Sigma.ι_map τ q)

/-- A commuting ordinary module square gives its affine pullback section
equation, using the actual adjunction-unit section map. -/
private theorem pullbackSquare_affine {X Y : Scheme.{u}} (f : Y ⟶ X)
    {M D : X.Modules} {M' D' : Y.Modules} (π : M ⟶ D) (π' : M' ⟶ D')
    (τ : (Scheme.Modules.pullback f).obj D ⟶ D')
    (t : (Scheme.Modules.pullback f).obj M ⟶ M')
    (square : (Scheme.Modules.pullback f).map π ≫ τ = t ≫ π')
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (x : M.val.obj (op U.1)) :
    τ.val.app (op V.1) (affinePullbackSectionsMap f D U V inside (π.val.app (op U.1) x)) =
      π'.val.app (op V.1) (t.val.app (op V.1) (affinePullbackSectionsMap f M U V inside x)) := by
  have hn := affinePullbackSectionsMap_naturality f π U V inside x
  have hs : τ.val.app (op V.1)
        (((Scheme.Modules.pullback f).map π).val.app (op V.1)
          (affinePullbackSectionsMap f M U V inside x)) =
      π'.val.app (op V.1)
        (t.val.app (op V.1) (affinePullbackSectionsMap f M U V inside x)) :=
    congrArg (fun m : (Scheme.Modules.pullback f).obj M ⟶ D' =>
      m.val.app (op V.1) (affinePullbackSectionsMap f M U V inside x)) square
  exact (congrArg (τ.val.app (op V.1)) hn.symm).trans hs

/-- The ordinary coproduct pullback comparison and a component projection
square compute the image of each included original affine section. -/
private theorem sumProjection_affine {X Y : Scheme.{u}} (f : Y ⟶ X) {ι : Type u}
    (D : ι → X.Modules) (D' : ι → Y.Modules)
    (τ : ∀ i, (Scheme.Modules.pullback f).obj (D i) ⟶ D' i) (q : ι)
    {M : X.Modules} {M' : Y.Modules} (π : M ⟶ D q) (π' : M' ⟶ D' q)
    (t : (Scheme.Modules.pullback f).obj M ⟶ M')
    (square : (Scheme.Modules.pullback f).map π ≫ τ q = t ≫ π')
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (x : M.val.obj (op U.1)) :
    (inv (sigmaComparison (Scheme.Modules.pullback f) D) ≫ Limits.Sigma.map τ).val.app (op V.1)
        (affinePullbackSectionsMap f (∐ D) U V inside
          ((Sigma.ι D q).val.app (op U.1) (π.val.app (op U.1) x))) =
      (Sigma.ι D' q).val.app (op V.1)
        (π'.val.app (op V.1) (t.val.app (op V.1) (affinePullbackSectionsMap f M U V inside x))) := by
  calc
    _ = (Limits.Sigma.map τ).val.app (op V.1)
        ((inv (sigmaComparison (Scheme.Modules.pullback f) D)).val.app (op V.1)
          (affinePullbackSectionsMap f (∐ D) U V inside
            ((Sigma.ι D q).val.app (op U.1) (π.val.app (op U.1) x)))) :=
      moduleComp_apply _ _ _ _
    _ = (Limits.Sigma.map τ).val.app (op V.1)
        ((Sigma.ι (fun i => (Scheme.Modules.pullback f).obj (D i)) q).val.app (op V.1)
          (affinePullbackSectionsMap f (D q) U V inside (π.val.app (op U.1) x))) :=
      congrArg ((Limits.Sigma.map τ).val.app (op V.1))
        (affinePullbackSectionsMap_sigma_ι f D q U V inside (π.val.app (op U.1) x))
    _ = (Sigma.ι D' q).val.app (op V.1)
        ((τ q).val.app (op V.1)
          (affinePullbackSectionsMap f (D q) U V inside (π.val.app (op U.1) x))) :=
      coproductMap_ι_apply _ _ τ q _ _
    _ = _ := congrArg ((Sigma.ι D' q).val.app (op V.1))
      (pullbackSquare_affine f π π' (τ q) t square U V inside x)

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k}
  (P : StackQuantityProblem B) (valid : P.Valid)
  (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The actual total transition can be read with any proved locally split
original carriers, before any concrete quotient family is substituted. -/
private theorem quantityTransition_eq {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (hD' : ∀ j, (B.setCarrier T' j).IsLocallySplit) :
    (P.quantitySheaf valid atlas hA).transition f =
      (originalQuantityCoproductPullbackIso P valid f hD hD').hom := rfl

/-- The actual original coproduct comparison is its native inverse sum
comparison followed by the proved original quantity-type comparisons. -/
private theorem quantityCoproductPullback_hom {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (hD' : ∀ j, (B.setCarrier T' j).IsLocallySplit) :
    (originalQuantityCoproductPullbackIso P valid f hD hD').hom =
      inv (sigmaComparison (Scheme.Modules.pullback f.base)
        (fun q => originalQuantityTypeSheaf B (P.quantities.type q) T hD)) ≫
      Limits.Sigma.map (fun q =>
        (B.quantityTypePullbackIso valid.1 valid.2.1 valid.2.2.2.2.1
          f hD hD' (P.quantities.type q)).hom) := rfl

/-- Every original quantity application pulls back through the actual total
quantity transition to its original target coproduct/cokernel image. The two
common charts are arbitrary and no generator transport conclusion is input. -/
theorem quantitySheafAffineEquiv_quantityGenerator_pullback
    {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (c : CommonSplittingChart B T) (c' : CommonSplittingChart B T')
    (U : T.base.affineOpens) (V : T'.base.affineOpens)
    (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) (q : P.quantities.Quantity) :
    letI := B.affineAlgebra T U
    ∀ x : (P.quantities.type q).generators.interpret (B.affineCarriers T c U),
      ((P.quantitySheaf valid atlas hA).transition f).val.app (op V.1)
        (affinePullbackSectionsMap f.base ((P.quantitySheaf valid atlas hA).module T) U V inside
          (P.quantitySheafAffineEquiv valid atlas hA T c U
            (quantityGenerator (B.affineOperations valid.1 T c U) P.quantities q x))) =
      (Sigma.ι (fun j => originalQuantityTypeSheaf B (P.quantities.type j) T'
          c'.carriers_locallySplit) q).val.app (op V.1)
        ((cokernel.π (B.sheafLinearExpression T' c'.carriers_locallySplit
          (P.quantities.type q).differential)).val.app (op V.1)
          ((B.typeTransition valid.1 f c.carriers_locallySplit c'.carriers_locallySplit
              (P.quantities.type q).generators).val.app (op V.1)
            (affinePullbackSectionsMap f.base
              (linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T)
                c.carriers_locallySplit (P.quantities.type q).generators) U V inside
              (B.affineTypeEquiv valid.1 T c U (P.quantities.type q).generators x)))) := by
  letI := B.affineAlgebra T U
  intro x
  let D := fun j => originalQuantityTypeSheaf B (P.quantities.type j) T c.carriers_locallySplit
  let D' := fun j => originalQuantityTypeSheaf B (P.quantities.type j) T' c'.carriers_locallySplit
  let τ := fun j => (B.quantityTypePullbackIso valid.1 valid.2.1 valid.2.2.2.2.1
    f c.carriers_locallySplit c'.carriers_locallySplit (P.quantities.type j)).hom
  have square := B.quantityTypePullbackIso_π valid.1 valid.2.1 valid.2.2.2.2.1
    f c.carriers_locallySplit c'.carriers_locallySplit (P.quantities.type q)
  have diagram := sumProjection_affine f.base D D' τ q
    (cokernel.π (B.sheafLinearExpression T c.carriers_locallySplit
      (P.quantities.type q).differential))
    (cokernel.π (B.sheafLinearExpression T' c'.carriers_locallySplit
      (P.quantities.type q).differential))
    (B.typeTransition valid.1 f c.carriers_locallySplit c'.carriers_locallySplit
      (P.quantities.type q).generators)
    square U V inside (B.affineTypeEquiv valid.1 T c U (P.quantities.type q).generators x)
  have generator := quantitySheafAffineEquiv_quantityGenerator P valid atlas hA T c U q x
  rewrite [quantityTransition_eq P valid atlas hA f c.carriers_locallySplit c'.carriers_locallySplit]
  rewrite [quantityCoproductPullback_hom P valid f c.carriers_locallySplit c'.carriers_locallySplit]
  exact (congrArg (fun z : ((P.quantitySheaf valid atlas hA).module T).val.obj (op U.1) =>
    (inv (sigmaComparison (Scheme.Modules.pullback f.base) D) ≫ Limits.Sigma.map τ).val.app (op V.1)
      (affinePullbackSectionsMap f.base ((P.quantitySheaf valid atlas hA).module T) U V inside z))
    generator).trans diagram

end SHIGURE.StackQuantities.ResidualComparisons
