import Formal.SHIGURE.Part2.StackQuantities.FixedSetResidualCoefficients
import Formal.SHIGURE.Part2.Schemes.RelativeSpecAffineBase

/-! # From the actual fixed-set affine quotient to its original Law scheme

The affine quotient comparison preserves the full original coefficient action.
Its composition with the proved original coordinate quotient therefore gives
an isomorphism over the original coefficient spectrum.
-/

noncomputable section

namespace SHIGURE.StackQuantities.FixedSetRelativeSpectrum

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open SHIGURE.Quantities FixedSetResidualCoefficients

universe u

variable {k : Type u} [CommRing k] {sig : SHIGURE.Signature.{u}}
  {A : SHIGURE.Structure sig} (L : Presentation k A)

/-- The original quotient comparison transports the actual structure-ring
action through the actual coefficient-spectrum section isomorphism. -/
theorem quotientEquiv_scalars
    (G : ∀ l, InputGenerators (baseCarriers L) ((baseLaws L).inputs l))
    (a : Γ(Spec (CommRingCat.of k), ⊤)) :
    letI : Algebra k (baseQuantityAlgebra L) := baseQuantityAlgebraStructure L
    baseResidualQuotientEquiv L G
      (algebraMap Γ(Spec (CommRingCat.of k), ⊤)
        (baseQuantityAlgebra L ⧸ baseResidualIdeal L G) a) =
      algebraMap k L.LawAlgebra ((Scheme.ΓSpecIso (CommRingCat.of k)).hom a) := by
  letI : Algebra k Γ(Spec (CommRingCat.of k), ⊤) :=
    (fixedSetPrimitiveStructure L).affineAlgebra (baseTest (k := k)) (baseAffine (k := k))
  letI : Algebra k (baseQuantityAlgebra L) := baseQuantityAlgebraStructure L
  have h : algebraMap k Γ(Spec (CommRingCat.of k), ⊤)
      ((Scheme.ΓSpecIso (CommRingCat.of k)).hom a) = a := by
    rewrite [base_algebraMap]
    exact (Scheme.ΓSpecIso (CommRingCat.of k)).hom_inv_id_apply a
  have q := (baseResidualQuotientEquiv L G).commutes
    ((Scheme.ΓSpecIso (CommRingCat.of k)).hom a)
  change baseResidualQuotientEquiv L G
    (Ideal.Quotient.mk (baseResidualIdeal L G)
      (algebraMap k (baseQuantityAlgebra L)
        ((Scheme.ΓSpecIso (CommRingCat.of k)).hom a))) = _ at q
  change baseResidualQuotientEquiv L G
    (Ideal.Quotient.mk (baseResidualIdeal L G)
      (algebraMap Γ(Spec (CommRingCat.of k), ⊤) (baseQuantityAlgebra L) a)) = _
  change baseResidualQuotientEquiv L G
    (Ideal.Quotient.mk (baseResidualIdeal L G)
      (algebraMap Γ(Spec (CommRingCat.of k), ⊤) (baseQuantityAlgebra L)
        (algebraMap k Γ(Spec (CommRingCat.of k), ⊤)
          ((Scheme.ΓSpecIso (CommRingCat.of k)).hom a)))) = _ at q
  rewrite [h] at q
  exact q

/-- A genuine structure-ring algebra comparison with the original formal
quotient identifies the relative spectrum with the original Chapter 5 Law
scheme, with its original structural morphism. -/
def spectrumIsoOfAffineQuotient
    (C : QuasiCoherentAlgebra (Spec (CommRingCat.of k)))
    (G : ∀ l, InputGenerators (baseCarriers L) ((baseLaws L).inputs l))
    (e : letI : Algebra Γ(Spec (CommRingCat.of k), ⊤)
          (C.algebraSheaf.right.val.obj (.op ⊤)) :=
            (C.algebraSheaf.hom.val.app (.op ⊤)).hom.toAlgebra
      C.algebraSheaf.right.val.obj (.op ⊤) ≃ₐ[Γ(Spec (CommRingCat.of k), ⊤)]
        (baseQuantityAlgebra L ⧸ baseResidualIdeal L G)) :
    Over.mk C.projection ≅ L.lawScheme := by
  letI : Algebra Γ(Spec (CommRingCat.of k), ⊤)
      (C.algebraSheaf.right.val.obj (.op ⊤)) :=
    (C.algebraSheaf.hom.val.app (.op ⊤)).hom.toAlgebra
  letI : Algebra k (baseQuantityAlgebra L) := baseQuantityAlgebraStructure L
  let d : C.algebraSheaf.right.val.obj (.op ⊤) ≅ CommRingCat.of L.LawAlgebra :=
    (e.toRingEquiv.trans (baseResidualQuotientEquiv L G).toRingEquiv).toCommRingCatIso
  refine QuasiCoherentAlgebra.affineBaseIsoOfSheafSections C L.LawAlgebra d ?_
  ext a
  change baseResidualQuotientEquiv L G (e (C.algebraSheaf.hom.val.app (.op ⊤) a)) = _
  have scalar := e.commutes a
  change e (C.algebraSheaf.hom.val.app (.op ⊤) a) =
    algebraMap Γ(Spec (CommRingCat.of k), ⊤)
      (baseQuantityAlgebra L ⧸ baseResidualIdeal L G) a at scalar
  rewrite [scalar]
  exact quotientEquiv_scalars L G a

end SHIGURE.StackQuantities.FixedSetRelativeSpectrum
