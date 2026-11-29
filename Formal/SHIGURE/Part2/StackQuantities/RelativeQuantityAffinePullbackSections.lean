import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityPullbackAffineGenerators
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualInputPullback

/-! # Actual affine scalar extension of original quantity sections

The affine comparison uses the actual quantity sheaf's quasi-coherent
pullback comparison and its original Cartesian transition. Its generator
formula is derived from the original quantity/cokernel computation and the
forward affine frame of the actual input pullback.
-/

noncomputable section
namespace SHIGURE.StackQuantities.ResidualComparisons
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pseudofunctor Opposite SchemeDescent
open scoped TensorProduct
universe u

/-- Actual scalar extension followed by an ordinary Cartesian module map.
Module objects and the transition are binders before quantity specialization. -/
private def moduleAffinePullbackEquiv {X Y : Scheme.{u}} (f : Y ⟶ X)
    (M : X.Modules) (N : Y.Modules) (qcM : IsQuasiCoherentModule M)
    (τ : (Scheme.Modules.pullback f).obj M ⟶ N) [IsIso τ]
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1) :
    letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
    (Γ(Y, V.1) ⊗[Γ(X, U.1)] M.val.obj (op U.1)) ≃ₗ[Γ(Y, V.1)] N.val.obj (op V.1) := by
  letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
  exact (affinePullbackSectionsEquiv f M qcM U V inside).trans
    (((SheafOfModules.evaluation Y.ringCatSheaf (op V.1)).mapIso (asIso τ)).toLinearEquiv)

/-- Unit tensors expose the actual adjunction-unit section pull and the
given native transition, before any concrete quantity data are substituted. -/
private theorem moduleAffinePullbackEquiv_unit {X Y : Scheme.{u}} (f : Y ⟶ X)
    (M : X.Modules) (N : Y.Modules) (qcM : IsQuasiCoherentModule M)
    (τ : (Scheme.Modules.pullback f).obj M ⟶ N) [IsIso τ]
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (x : M.val.obj (op U.1)) :
    letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
    moduleAffinePullbackEquiv f M N qcM τ U V inside (1 ⊗ₜ[Γ(X, U.1)] x) =
      τ.val.app (op V.1) (affinePullbackSectionsMap f M U V inside x) := by
  letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
  exact congrArg (τ.val.app (op V.1)) (affinePullbackSectionsEquiv_unit f M qcM U V inside x)

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k}
  (P : StackQuantityProblem B) (valid : P.Valid)
  (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- Actual quantity sections after scalar extension are identified with
the target quantity sections by the original Cartesian transition.
Quasi-coherence and invertibility are proved from the original valid problem
and common splitting atlas; neither is a new comparison input. -/
def quantitySheafAffinePullbackEquiv {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (U : T.base.affineOpens) (V : T'.base.affineOpens)
    (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) :
    letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) :=
      (f.base.appLE U.1 V.1 inside).hom.toAlgebra
    (Γ(T'.base, V.1) ⊗[Γ(T.base, U.1)]
      ((P.quantitySheaf valid atlas hA).module T).val.obj (op U.1)) ≃ₗ[Γ(T'.base, V.1)]
        ((P.quantitySheaf valid atlas hA).module T').val.obj (op V.1) := by
  letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) :=
    (f.base.appLE U.1 V.1 inside).hom.toAlgebra
  let Q := P.quantitySheaf valid atlas hA
  haveI : IsIso (Q.transition f) := P.quantitySheaf_isCartesian valid atlas hA f
  exact moduleAffinePullbackEquiv f.base (Q.module T) (Q.module T')
    (P.quantitySheaf_quasiCoherent valid atlas hA T) (Q.transition f) U V inside

/-- Unit tensors in the actual quantity comparison are the original
affine section pull followed by the original quantity transition. -/
theorem quantitySheafAffinePullbackEquiv_unit {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (U : T.base.affineOpens) (V : T'.base.affineOpens)
    (inside : V.1 ≤ f.base ⁻¹ᵁ U.1)
    (x : ((P.quantitySheaf valid atlas hA).module T).val.obj (op U.1)) :
    letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) :=
      (f.base.appLE U.1 V.1 inside).hom.toAlgebra
    quantitySheafAffinePullbackEquiv P valid atlas hA f U V inside
        (1 ⊗ₜ[Γ(T.base, U.1)] x) =
      ((P.quantitySheaf valid atlas hA).transition f).val.app (op V.1)
        (affinePullbackSectionsMap f.base ((P.quantitySheaf valid atlas hA).module T)
          U V inside x) := by
  letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) :=
    (f.base.appLE U.1 V.1 inside).hom.toAlgebra
  let Q := P.quantitySheaf valid atlas hA
  haveI : IsIso (Q.transition f) := P.quantitySheaf_isCartesian valid atlas hA f
  exact moduleAffinePullbackEquiv_unit f.base (Q.module T) (Q.module T')
    (P.quantitySheaf_quasiCoherent valid atlas hA T) (Q.transition f) U V inside x

/-- The forward input frame identifies the native cokernel/coproduct
image with the target original quantity generator on the pulled chart. -/
private theorem quantityGenerator_transition {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) (V : T'.base.affineOpens)
    (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) (q : P.quantities.Quantity) :
    letI := B.affineAlgebra T U
    letI := B.affineAlgebra T' V
    ∀ x : (P.quantities.type q).generators.interpret (B.affineCarriers T c U),
      ((P.quantitySheaf valid atlas hA).transition f).val.app (op V.1)
        (affinePullbackSectionsMap f.base ((P.quantitySheaf valid atlas hA).module T) U V inside
          (P.quantitySheafAffineEquiv valid atlas hA T c U
            (quantityGenerator (B.affineOperations valid.1 T c U) P.quantities q x))) =
      P.quantitySheafAffineEquiv valid atlas hA T'
        (ResidualTransport.pullbackCommonChart valid.1 f c) V
        (quantityGenerator
          (B.affineOperations valid.1 T' (ResidualTransport.pullbackCommonChart valid.1 f c) V)
          P.quantities q
          (ResidualInputPullback.affineInputPullback valid.1 f c U V inside
            (P.quantities.type q).generators x)) := by
  letI := B.affineAlgebra T U
  letI := B.affineAlgebra T' V
  intro x
  let c' := ResidualTransport.pullbackCommonChart valid.1 f c
  let x' := ResidualInputPullback.affineInputPullback valid.1 f c U V inside
    (P.quantities.type q).generators x
  have hg := quantitySheafAffineEquiv_quantityGenerator_pullback P valid atlas hA
    f c c' U V inside q x
  have hf := ResidualInputPullback.affineInputPullback_affineTypeEquiv valid.1
    f c U V inside (P.quantities.type q).generators x
  have ht := quantitySheafAffineEquiv_quantityGenerator P valid atlas hA T' c' V q x'
  have htail := congrArg
    (fun z : (linearTypeSheaf (fun s => (B.moduleCarrier s).module T') (B.setCarrier T')
        c'.carriers_locallySplit (P.quantities.type q).generators).val.obj (op V.1) =>
      (Sigma.ι (fun j => originalQuantityTypeSheaf B (P.quantities.type j) T'
          c'.carriers_locallySplit) q).val.app (op V.1)
        ((cokernel.π (B.sheafLinearExpression T' c'.carriers_locallySplit
          (P.quantities.type q).differential)).val.app (op V.1) z)) hf
  exact hg.trans (ht.trans htail).symm

/-- Actual scalar extension sends every original quantity generator to
the original target generator with its actual pulled-back input. -/
theorem quantitySheafAffinePullbackEquiv_quantityGenerator
    {T T' : CoGrothendieck F} (f : T' ⟶ T) (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) (V : T'.base.affineOpens)
    (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) (q : P.quantities.Quantity) :
    letI := B.affineAlgebra T U
    letI := B.affineAlgebra T' V
    letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) :=
      (f.base.appLE U.1 V.1 inside).hom.toAlgebra
    ∀ x : (P.quantities.type q).generators.interpret (B.affineCarriers T c U),
      quantitySheafAffinePullbackEquiv P valid atlas hA f U V inside
        (1 ⊗ₜ[Γ(T.base, U.1)] P.quantitySheafAffineEquiv valid atlas hA T c U
          (quantityGenerator (B.affineOperations valid.1 T c U) P.quantities q x)) =
      P.quantitySheafAffineEquiv valid atlas hA T'
        (ResidualTransport.pullbackCommonChart valid.1 f c) V
        (quantityGenerator
          (B.affineOperations valid.1 T' (ResidualTransport.pullbackCommonChart valid.1 f c) V)
          P.quantities q
          (ResidualInputPullback.affineInputPullback valid.1 f c U V inside
            (P.quantities.type q).generators x)) := by
  letI := B.affineAlgebra T U
  letI := B.affineAlgebra T' V
  letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) :=
    (f.base.appLE U.1 V.1 inside).hom.toAlgebra
  intro x
  exact (quantitySheafAffinePullbackEquiv_unit P valid atlas hA f U V inside
    (P.quantitySheafAffineEquiv valid atlas hA T c U
      (quantityGenerator (B.affineOperations valid.1 T c U) P.quantities q x))).trans
        (quantityGenerator_transition P valid atlas hA f c U V inside q x)

end SHIGURE.StackQuantities.ResidualComparisons
