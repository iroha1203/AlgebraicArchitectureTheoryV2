import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualNativeCoordinatePullback
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualNativeIdeals

/-! # Actual images of original chart residual ideals under pullback

The native ideal comparison is derived from the original written Law ideal
and the actual symmetric-algebra pullback. The source module is kept separate.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualNativeIdealImages
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualCharts ResidualTransport ResidualPullbackWrittenIdeals ResidualNativeIdeals
universe u

/-- A commuting coefficient square transports the original ideal-image identity to its target
ring. -/
private theorem idealMap_commute {A B C D : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (I : Ideal A) (J : Ideal B) (w : A →+* C) (w' : B →+* D)
    (φ : A →+* B) (r : C →+* D) (image : I.map φ = J)
    (square : r.comp w = w'.comp φ) :
    (I.map w).map r = J.map w' := by
  rewrite [Ideal.map_map, square, ← Ideal.map_map, image]
  rfl

/-- Two successive frame changes preserve the original ideal-image identity under the same
coefficient square. -/
private theorem idealMap_frames_commute {A B C D E G : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D] [CommRing E] [CommRing G]
    (I : Ideal A) (J : Ideal B) (w : A →+* C) (w' : B →+* D)
    (n : C →+* E) (n' : D →+* G) (φ : A →+* B) (r : E →+* G)
    (image : I.map φ = J) (square : r.comp (n.comp w) = (n'.comp w').comp φ) :
    ((I.map w).map n).map r = (J.map w').map n' := by
  exact (congrArg (fun K : Ideal E => K.map r) (Ideal.map_map (I := I) w n)).trans
    ((idealMap_commute I J (n.comp w) (n'.comp w') φ r image square).trans
      (Ideal.map_map (I := J) w' n').symm)

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The actual native image ideal on the pulled chart is the image of the
original native ideal. No flatness is asserted for its source-module map. -/
theorem atlasPieceNativeIdeal_pullback {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c)
    (U : T.base.affineOpens) (V : T'.base.affineOpens)
    (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) :
    let Q := P.quantitySheaf valid atlas hA
    letI : IsIso (Q.transition f) := P.quantitySheaf_isCartesian valid atlas hA f
    (nativeIdeal (Q.module T) (P.quantitySheaf_quasiCoherent valid atlas hA T)
        (fun W => atlasPieceIdeal P valid atlas hA T c d W) U).map
      (SymmetricAlgebraAffinePullback.sectionRingHom f.base (Q.module T)
        (asIso (Q.transition f)) U V inside) =
    nativeIdeal (Q.module T') (P.quantitySheaf_quasiCoherent valid atlas hA T')
      (fun W => atlasPieceIdeal P valid atlas hA T'
        (pullbackCommonChart valid.1 f c) (pullbackCommonLawChart P valid.1 f c d) W) V := by
  let Q := P.quantitySheaf valid atlas hA
  let E : T.base.Modules := Q.module T
  let E' : T'.base.Modules := Q.module T'
  let qc : IsQuasiCoherentModule E := P.quantitySheaf_quasiCoherent valid atlas hA T
  let qc' : IsQuasiCoherentModule E' := P.quantitySheaf_quasiCoherent valid atlas hA T'
  haveI : IsIso (Q.transition f) := P.quantitySheaf_isCartesian valid atlas hA f
  let c' := pullbackCommonChart valid.1 f c
  let d' := pullbackCommonLawChart P valid.1 f c d
  letI := B.affineAlgebra T U
  letI := B.affineAlgebra T' V
  letI : Algebra Γ(T.base, U.1) ((SymmetricAlgebraSheaf.algebra E).right.val.obj (op U.1)) :=
    ((SymmetricAlgebraSheaf.algebra E).hom.val.app (op U.1)).hom.toAlgebra
  letI : Algebra Γ(T'.base, V.1) ((SymmetricAlgebraSheaf.algebra E').right.val.obj (op V.1)) :=
    ((SymmetricAlgebraSheaf.algebra E').hom.val.app (op V.1)).hom.toAlgebra
  let L := P.laws.instantiate (B.affineCarriers T c U) (P.allowedSets T c d U)
  let L' := P.laws.instantiate (B.affineCarriers T' c' V) (P.allowedSets T' c' d' V)
  let I := residualIdeal (B.affineOperations valid.1 T c U) (B.affineSetOperations T c U)
    P.quantities L (fun l => canonicalInputGenerators (L.inputs l))
  let J := residualIdeal (B.affineOperations valid.1 T' c' V) (B.affineSetOperations T' c' V)
    P.quantities L' (fun l => canonicalInputGenerators (L'.inputs l))
  let w := (writtenCoordinateIso P valid atlas hA T c U).toRingHom
  let w' := (writtenCoordinateIso P valid atlas hA T' c' V).toRingHom
  let n := (SymmetricAlgebraSheaf.affineSectionIso E qc U).toRingHom
  let n' := (SymmetricAlgebraSheaf.affineSectionIso E' qc' V).toRingHom
  let φ := affineWrittenCoordinatePullback P valid f c U V inside
  let r := SymmetricAlgebraAffinePullback.sectionRingHom f.base E (asIso (Q.transition f)) U V inside
  have image : I.map φ = J := writtenResidualIdeal_pullback P valid f c d U V inside
  have square : r.comp (n.comp w) = (n'.comp w').comp φ := by
    apply RingHom.ext
    intro z
    exact affineWrittenCoordinatePullback_native P valid atlas hA f c U V inside z
  unfold nativeIdeal atlasPieceIdeal
  change ((I.map w).map n).map r = (J.map w').map n'
  exact idealMap_frames_commute I J w w' n n' φ r image square

end SHIGURE.StackQuantities.ResidualNativeIdealImages
