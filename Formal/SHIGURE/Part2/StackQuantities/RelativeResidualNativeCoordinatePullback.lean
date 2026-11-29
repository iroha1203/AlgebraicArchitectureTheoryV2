import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualPullbackWrittenIdeals
import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityAffinePullbackSections
import Formal.SHIGURE.Part2.Schemes.SymmetricAlgebraAffinePullback

/-! # Native pullback in the original written quantity coordinates

The actual symmetric-algebra section pull is identified with the written
coordinate map before any ideal or image is considered. Scalars and original
quantity applications determine the coefficient ring map; the actual affine
section comparison then gives the native equation.
-/

noncomputable section
namespace SHIGURE.StackQuantities.ResidualPullbackWrittenIdeals
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pseudofunctor Opposite SchemeDescent
open ResidualComparisons ResidualCharts ResidualTransport ResidualPullbackCarriers
open ResidualPrimitivePullback
open scoped TensorProduct Classical
universe u

section OrdinaryCoordinates
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {S J : Type u} {σ : PrimitiveLinearSignature S J} {C : AffineCarriers R S J}
  (ops : PrimitiveLinearInterpretation C σ) (Q : QuantitySignature k S J σ)

/-- Ring maps from the written quantity algebra are determined by scalars
and original input representatives of each relation quotient. -/
private theorem quantityRingHom_ext {A : Type u} [CommRing A]
    (φ ψ : SymmetricAlgebra R (quantityModule ops Q) →+* A)
    (scalar : ∀ r, φ (algebraMap R _ r) = ψ (algebraMap R _ r))
    (generator : ∀ q (x : (Q.type q).generators.interpret C),
      φ (SymmetricAlgebra.ι R _ (quantityGenerator ops Q q x)) =
        ψ (SymmetricAlgebra.ι R _ (quantityGenerator ops Q q x))) : φ = ψ := by
  apply SymmetricAlgebraSheaf.ringHom_ext scalar
  intro m
  have h : φ.toAddMonoidHom.comp (SymmetricAlgebra.ι R (quantityModule ops Q)).toAddMonoidHom =
      ψ.toAddMonoidHom.comp (SymmetricAlgebra.ι R (quantityModule ops Q)).toAddMonoidHom := by
    apply DFinsupp.addHom_ext
    intro q y
    obtain ⟨x, rfl⟩ := ((Q.type q).differential.eval ops).range.mkQ_surjective y
    exact generator q x
  exact DFunLike.congr_fun h m

/-- An ordinary scalar-extension coordinate square follows from its scalar
and original quantity-generator equations. Native sheaf objects are absent. -/
private theorem quantityCoordinateSquare
    {A A' D A₀ : Type u} [CommRing A] [Algebra R A]
    [CommRing A'] [Algebra A A'] [CommRing D] [Algebra A D]
    [CommRing A₀] [Algebra R A₀]
    (eU : SymmetricAlgebra R (quantityModule ops Q) ≃ₐ[R] A₀)
    (eV : A' ≃ₐ[A] D) (eS : (A ⊗[R] A₀) ≃ₐ[A] D)
    (κ : SymmetricAlgebra R (quantityModule ops Q) →+* A')
    (scalar : ∀ r, eS (1 ⊗ₜ[R] eU (algebraMap R _ r)) = eV (κ (algebraMap R _ r)))
    (generator : ∀ q (x : (Q.type q).generators.interpret C),
      eS (1 ⊗ₜ[R] eU (SymmetricAlgebra.ι R _ (quantityGenerator ops Q q x))) =
        eV (κ (SymmetricAlgebra.ι R _ (quantityGenerator ops Q q x))))
    (z : SymmetricAlgebra R (quantityModule ops Q)) :
    eS (1 ⊗ₜ[R] eU z) = eV (κ z) := by
  let φ := eS.toRingHom.comp
    ((Algebra.TensorProduct.includeRight : A₀ →ₐ[R] A ⊗[R] A₀).toRingHom.comp eU.toRingHom)
  let ψ := eV.toRingHom.comp κ
  have h : φ = ψ := quantityRingHom_ext ops Q φ ψ scalar generator
  exact congrArg (fun f => f z) h

/-- An ordinary target coordinate isomorphism retains the actual coefficient
map of the original quantity scalar extension. -/
private theorem quantityCoordinate_scalar
    (A D : Type u) [CommRing A] [Algebra R A] [Algebra k A] [IsScalarTower k R A]
    [CommRing D] [Algebra A D]
    (e : SymmetricAlgebra A (quantityModule (ops.baseChange A) Q) ≃ₐ[A] D) (r : R) :
    e (quantityBaseChangeMap ops Q A (algebraMap R (SymmetricAlgebra R (quantityModule ops Q)) r)) =
      algebraMap A D (algebraMap R A r) :=
  (congrArg e (ResidualGeometry.quantityBaseChangeMap_scalar ops Q A r)).trans (e.commutes _)

end OrdinaryCoordinates

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
  (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The actual written coordinate map transports scalar coefficients by the
original section-ring map; its ordinary scalar-extension tower is constructed. -/
private theorem writtenPullback_scalar {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (c : CommonSplittingChart B T) (U : T.base.affineOpens) (V : T'.base.affineOpens)
    (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) (r : Γ(T.base, U.1)) :
    letI := B.affineAlgebra T U
    letI := B.affineAlgebra T' V
    affineWrittenCoordinatePullback P valid f c U V inside
      (algebraMap Γ(T.base, U.1) _ r) =
      algebraMap Γ(T'.base, V.1) _ ((f.base.appLE U.1 V.1 inside).hom r) := by
  letI := B.affineAlgebra T U
  letI := B.affineAlgebra T' V
  letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) :=
    (f.base.appLE U.1 V.1 inside).hom.toAlgebra
  letI : IsScalarTower k Γ(T.base, U.1) Γ(T'.base, V.1) :=
    affineAlgebra_pullbackTower valid.2.2.2.2.1 f U V inside
  let ops := B.affineOperations valid.1 T c U
  let ops' := B.affineOperations valid.1 T' (pullbackCommonChart valid.1 f c) V
  let h := affinePullbackCarrierIso valid.1 f c U V inside
  let hp := affinePullbackCarrierIso_preserves valid.1 valid.2.1 valid.2.2.2.2.1 f c U V inside
  let φ := quantityCoordinateComparison h (ops.baseChange Γ(T'.base, V.1)) ops' hp P.quantities
  change φ (quantityBaseChangeMap ops P.quantities Γ(T'.base, V.1)
    (algebraMap Γ(T.base, U.1) _ r)) = _
  exact quantityCoordinate_scalar ops P.quantities Γ(T'.base, V.1) _ φ r

/-- The actual symmetric coefficient comparison agrees with written
coordinate transport on each original quantity application. -/
private theorem symmetricWrittenGenerator_pullback
    {T T' : CoGrothendieck F} (f : T' ⟶ T) (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) (V : T'.base.affineOpens)
    (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) (q : P.quantities.Quantity) :
    letI := B.affineAlgebra T U
    letI := B.affineAlgebra T' V
    letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) :=
      (f.base.appLE U.1 V.1 inside).hom.toAlgebra
    let Q := P.quantitySheaf valid atlas hA
    letI : IsIso (Q.transition f) := P.quantitySheaf_isCartesian valid atlas hA f
    ∀ x : (P.quantities.type q).generators.interpret (B.affineCarriers T c U),
      SymmetricAlgebraAffinePullback.symmetricSectionsEquiv f.base (Q.module T)
          (P.quantitySheaf_quasiCoherent valid atlas hA T) (asIso (Q.transition f)) U V inside
        (1 ⊗ₜ[Γ(T.base, U.1)] writtenCoordinateIso P valid atlas hA T c U
          (SymmetricAlgebra.ι Γ(T.base, U.1) _
            (quantityGenerator (B.affineOperations valid.1 T c U) P.quantities q x))) =
      writtenCoordinateIso P valid atlas hA T' (pullbackCommonChart valid.1 f c) V
        (affineWrittenCoordinatePullback P valid f c U V inside
          (SymmetricAlgebra.ι Γ(T.base, U.1) _
            (quantityGenerator (B.affineOperations valid.1 T c U) P.quantities q x))) := by
  letI := B.affineAlgebra T U
  letI := B.affineAlgebra T' V
  letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) :=
    (f.base.appLE U.1 V.1 inside).hom.toAlgebra
  let Q := P.quantitySheaf valid atlas hA
  haveI : IsIso (Q.transition f) := P.quantitySheaf_isCartesian valid atlas hA f
  dsimp (config := { proj := false, iota := false, beta := false }) only
  intro x
  let c' := pullbackCommonChart valid.1 f c
  let a := quantityGenerator (B.affineOperations valid.1 T c U) P.quantities q x
  let a' := quantityGenerator (B.affineOperations valid.1 T' c' V) P.quantities q
    (ResidualInputPullback.affineInputPullback valid.1 f c U V inside
      (P.quantities.type q).generators x)
  have hu := writtenCoordinateIso_ι P valid atlas hA T c U a
  have hv := writtenCoordinateIso_ι P valid atlas hA T' c' V a'
  have hw := affineWrittenCoordinatePullback_ι_generator P valid f c U V inside q x
  have hq := (quantitySheafAffinePullbackEquiv_unit P valid atlas hA f U V inside
    (P.quantitySheafAffineEquiv valid atlas hA T c U a)).symm.trans
      (quantitySheafAffinePullbackEquiv_quantityGenerator P valid atlas hA f c U V inside q x)
  have hs := SymmetricAlgebraAffinePullback.symmetricSectionsEquiv_unit_ι f.base (Q.module T)
    (P.quantitySheaf_quasiCoherent valid atlas hA T) (asIso (Q.transition f)) U V inside
    (P.quantitySheafAffineEquiv valid atlas hA T c U a)
  exact (congrArg (fun z => SymmetricAlgebraAffinePullback.symmetricSectionsEquiv f.base
    (Q.module T) (P.quantitySheaf_quasiCoherent valid atlas hA T) (asIso (Q.transition f))
      U V inside (1 ⊗ₜ[Γ(T.base, U.1)] z)) hu).trans
    (hs.trans ((congrArg (SymmetricAlgebra.ι Γ(T'.base, V.1)
      ((Q.module T').val.obj (op V.1))) hq).trans
        (hv.symm.trans (congrArg (writtenCoordinateIso P valid atlas hA T' c' V) hw.symm))))

/-- All written coefficient polynomials follow the actual symmetric
coefficient comparison; only the proved scalar and quantity cases are used. -/
private theorem symmetricWrittenCoordinate_pullback
    {T T' : CoGrothendieck F} (f : T' ⟶ T) (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) (V : T'.base.affineOpens) (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) :
    letI := B.affineAlgebra T U
    letI := B.affineAlgebra T' V
    letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) :=
      (f.base.appLE U.1 V.1 inside).hom.toAlgebra
    let Q := P.quantitySheaf valid atlas hA
    letI : IsIso (Q.transition f) := P.quantitySheaf_isCartesian valid atlas hA f
    ∀ z : SymmetricAlgebra Γ(T.base, U.1)
        (quantityModule (B.affineOperations valid.1 T c U) P.quantities),
      SymmetricAlgebraAffinePullback.symmetricSectionsEquiv f.base (Q.module T)
          (P.quantitySheaf_quasiCoherent valid atlas hA T) (asIso (Q.transition f)) U V inside
        (1 ⊗ₜ[Γ(T.base, U.1)] writtenCoordinateIso P valid atlas hA T c U z) =
      writtenCoordinateIso P valid atlas hA T' (pullbackCommonChart valid.1 f c) V
        (affineWrittenCoordinatePullback P valid f c U V inside z) := by
  letI := B.affineAlgebra T U
  letI := B.affineAlgebra T' V
  letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) :=
    (f.base.appLE U.1 V.1 inside).hom.toAlgebra
  let Q := P.quantitySheaf valid atlas hA
  haveI : IsIso (Q.transition f) := P.quantitySheaf_isCartesian valid atlas hA f
  dsimp (config := { proj := false, iota := false, beta := false }) only
  intro z
  let c' := pullbackCommonChart valid.1 f c
  let eU := writtenCoordinateIso P valid atlas hA T c U
  let eV := writtenCoordinateIso P valid atlas hA T' c' V
  let eS := SymmetricAlgebraAffinePullback.symmetricSectionsEquiv f.base (Q.module T)
    (P.quantitySheaf_quasiCoherent valid atlas hA T) (asIso (Q.transition f)) U V inside
  apply quantityCoordinateSquare (B.affineOperations valid.1 T c U) P.quantities
    eU eV eS (affineWrittenCoordinatePullback P valid f c U V inside) ?_ ?_ z
  · intro r
    have hu := eU.commutes r
    have hv := eV.commutes ((f.base.appLE U.1 V.1 inside).hom r)
    have hs := SymmetricAlgebraAffinePullback.symmetricSectionsEquiv_unit_scalar f.base
      (Q.module T) (P.quantitySheaf_quasiCoherent valid atlas hA T)
      (asIso (Q.transition f)) U V inside r
    have hw := writtenPullback_scalar P valid f c U V inside r
    exact (congrArg (fun w => eS (1 ⊗ₜ[Γ(T.base, U.1)] w)) hu).trans
      (hs.trans ((congrArg eV hw).trans hv).symm)
  · intro q x
    exact symmetricWrittenGenerator_pullback P valid atlas hA f c U V inside q x

/-- The native symmetric-algebra section pull in the original written
quantity coordinates is the actual written coordinate pullback. No ideal,
image, source, or descent compatibility is supplied as an extra input. -/
theorem affineWrittenCoordinatePullback_native
    {T T' : CoGrothendieck F} (f : T' ⟶ T) (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) (V : T'.base.affineOpens) (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) :
    letI := B.affineAlgebra T U
    letI := B.affineAlgebra T' V
    let Q := P.quantitySheaf valid atlas hA
    letI : IsIso (Q.transition f) := P.quantitySheaf_isCartesian valid atlas hA f
    ∀ z : SymmetricAlgebra Γ(T.base, U.1)
        (quantityModule (B.affineOperations valid.1 T c U) P.quantities),
      SymmetricAlgebraAffinePullback.sectionRingHom f.base (Q.module T) (asIso (Q.transition f)) U V inside
        (SymmetricAlgebraSheaf.affineSectionIso (Q.module T)
          (P.quantitySheaf_quasiCoherent valid atlas hA T) U
          (writtenCoordinateIso P valid atlas hA T c U z)) =
      SymmetricAlgebraSheaf.affineSectionIso (Q.module T')
        (P.quantitySheaf_quasiCoherent valid atlas hA T') V
        (writtenCoordinateIso P valid atlas hA T' (pullbackCommonChart valid.1 f c) V
          (affineWrittenCoordinatePullback P valid f c U V inside z)) := by
  letI := B.affineAlgebra T U
  letI := B.affineAlgebra T' V
  let Q := P.quantitySheaf valid atlas hA
  haveI : IsIso (Q.transition f) := P.quantitySheaf_isCartesian valid atlas hA f
  dsimp (config := { proj := false, iota := false, beta := false }) only
  intro z
  letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) :=
    (f.base.appLE U.1 V.1 inside).hom.toAlgebra
  have hn := SymmetricAlgebraAffinePullback.affineSectionIso_comm f.base (Q.module T)
    (P.quantitySheaf_quasiCoherent valid atlas hA T)
    (P.quantitySheaf_quasiCoherent valid atlas hA T') (asIso (Q.transition f)) U V inside
    (writtenCoordinateIso P valid atlas hA T c U z)
  have hc := symmetricWrittenCoordinate_pullback P valid atlas hA f c U V inside z
  exact hn.trans (congrArg (SymmetricAlgebraSheaf.affineSectionIso (Q.module T')
    (P.quantitySheaf_quasiCoherent valid atlas hA T') V) hc)

end SHIGURE.StackQuantities.ResidualPullbackWrittenIdeals
