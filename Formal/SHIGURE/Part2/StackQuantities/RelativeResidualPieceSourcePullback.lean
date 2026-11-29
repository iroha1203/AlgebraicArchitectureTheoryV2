import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualNativeIdealImages
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualNativeIdealPullback
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualPieceSourceMaps

/-! # Actual pullback of original common-piece residual sources

The comparison always starts from the full pulled-back source module.
Flatness is used only for invertibility of that comparison.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualPieceSources
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualCharts ResidualAffineIdeals ResidualTransport ResidualNativeIdeals ResidualNativeIdealImages
universe u
/-- The original inclusion square transports monicity across the source and ambient
isomorphisms. -/
private theorem mono_of_iso_inclusion_square {K : Type*} [Category* K]
    {A B C D : K} (m : A ⟶ B) (n : C ⟶ D) (a : A ≅ C) (b : B ≅ D)
    [Mono n] (square : a.hom ≫ n = m ≫ b.hom) : Mono m := by
  haveI : Mono (m ≫ b.hom) := square ▸ (inferInstance : Mono (a.hom ≫ n))
  exact mono_of_mono m b.hom

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The actual symmetric-algebra ambient comparison comes from the original
Cartesian quantity transition and the constructed native algebra pullback. -/
def chartAmbientPullbackIso {T T' : CoGrothendieck F} (f : T' ⟶ T) :
    (Scheme.Modules.pullback f.base).obj
      (algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra ((P.quantitySheaf valid atlas hA).module T))) ≅
    algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra ((P.quantitySheaf valid atlas hA).module T')) := by
  let Q := P.quantitySheaf valid atlas hA
  haveI : IsIso (Q.transition f) := P.quantitySheaf_isCartesian valid atlas hA f
  exact SymmetricAlgebraAffinePullback.underlyingModuleIso f.base (Q.module T)
    (P.quantitySheaf_quasiCoherent valid atlas hA T) (asIso (Q.transition f))

/-- The actual source comparison retains the full pulled-back original
ideal module, before mapping it into the target native chart ideal. -/
def chartSourcePullbackMap {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c) :
    (Scheme.Modules.pullback f.base).obj (chartSource P valid atlas hA T c d) ⟶
      chartSource P valid atlas hA T' (pullbackCommonChart valid.1 f c)
        (pullbackCommonLawChart P valid.1 f c d) := by
  let Q := P.quantitySheaf valid atlas hA
  let E : T.base.Modules := Q.module T
  let E' : T'.base.Modules := Q.module T'
  let qc : IsQuasiCoherentModule E := P.quantitySheaf_quasiCoherent valid atlas hA T
  let qc' : IsQuasiCoherentModule E' := P.quantitySheaf_quasiCoherent valid atlas hA T'
  haveI : IsIso (Q.transition f) := P.quantitySheaf_isCartesian valid atlas hA f
  let τ : (Scheme.Modules.pullback f.base).obj E ≅ E' := asIso (Q.transition f)
  let c' := pullbackCommonChart valid.1 f c
  let d' := pullbackCommonLawChart P valid.1 f c d
  let I : ∀ U : T.base.affineOpens,
      Ideal (SymmetricAlgebra Γ(T.base, U.1) (E.val.obj (op U.1))) :=
    fun U => atlasPieceIdeal P valid atlas hA T c d U
  let J : ∀ V : T'.base.affineOpens,
      Ideal (SymmetricAlgebra Γ(T'.base, V.1) (E'.val.obj (op V.1))) :=
    fun V => atlasPieceIdeal P valid atlas hA T' c' d' V
  have naturalI : ∀ (U V : T.base.affineOpens) (inside : V.1 ≤ U.1),
      (I U).map ((SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op).hom = I V := by
    intro U V inside
    exact atlasPieceIdeal_restriction P valid atlas hA T c d U V inside
  have naturalJ : ∀ (U V : T'.base.affineOpens) (inside : V.1 ≤ U.1),
      (J U).map ((SymmetricAlgebraSheaf.presheaf E').map (homOfLE inside).op).hom = J V := by
    intro U V inside
    exact atlasPieceIdeal_restriction P valid atlas hA T' c' d' U V inside
  have image : ∀ (U : T.base.affineOpens) (V : T'.base.affineOpens)
      (inside : V.1 ≤ f.base ⁻¹ᵁ U.1),
      (nativeIdeal E qc I U).map (SymmetricAlgebraAffinePullback.sectionRingHom f.base E τ U V inside) =
        nativeIdeal E' qc' J V := by
    intro U V inside
    exact atlasPieceNativeIdeal_pullback P valid atlas hA f c d U V inside
  change (Scheme.Modules.pullback f.base).obj (nativeIdealModule E qc I naturalI) ⟶
    nativeIdealModule E' qc' J naturalJ
  exact nativeIdealPullbackMap f.base E E' qc qc' τ I J naturalI naturalJ image

/-- The original inclusion commutes with the actual full-source comparison
for every structural arrow, including nonflat arrows. -/
theorem chartSourcePullbackMap_inclusion {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c) :
    chartSourcePullbackMap P valid atlas hA f c d ≫
      chartInclusion P valid atlas hA T' (pullbackCommonChart valid.1 f c)
        (pullbackCommonLawChart P valid.1 f c d) =
    (Scheme.Modules.pullback f.base).map (chartInclusion P valid atlas hA T c d) ≫
      (chartAmbientPullbackIso P valid atlas hA f).hom := by
  let Q := P.quantitySheaf valid atlas hA
  let E : T.base.Modules := Q.module T
  let E' : T'.base.Modules := Q.module T'
  let qc : IsQuasiCoherentModule E := P.quantitySheaf_quasiCoherent valid atlas hA T
  let qc' : IsQuasiCoherentModule E' := P.quantitySheaf_quasiCoherent valid atlas hA T'
  haveI : IsIso (Q.transition f) := P.quantitySheaf_isCartesian valid atlas hA f
  let τ : (Scheme.Modules.pullback f.base).obj E ≅ E' := asIso (Q.transition f)
  let c' := pullbackCommonChart valid.1 f c
  let d' := pullbackCommonLawChart P valid.1 f c d
  let I : ∀ U : T.base.affineOpens,
      Ideal (SymmetricAlgebra Γ(T.base, U.1) (E.val.obj (op U.1))) :=
    fun U => atlasPieceIdeal P valid atlas hA T c d U
  let J : ∀ V : T'.base.affineOpens,
      Ideal (SymmetricAlgebra Γ(T'.base, V.1) (E'.val.obj (op V.1))) :=
    fun V => atlasPieceIdeal P valid atlas hA T' c' d' V
  have naturalI : ∀ (U V : T.base.affineOpens) (inside : V.1 ≤ U.1),
      (I U).map ((SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op).hom = I V := by
    intro U V inside
    exact atlasPieceIdeal_restriction P valid atlas hA T c d U V inside
  have naturalJ : ∀ (U V : T'.base.affineOpens) (inside : V.1 ≤ U.1),
      (J U).map ((SymmetricAlgebraSheaf.presheaf E').map (homOfLE inside).op).hom = J V := by
    intro U V inside
    exact atlasPieceIdeal_restriction P valid atlas hA T' c' d' U V inside
  have image : ∀ (U : T.base.affineOpens) (V : T'.base.affineOpens)
      (inside : V.1 ≤ f.base ⁻¹ᵁ U.1),
      (nativeIdeal E qc I U).map (SymmetricAlgebraAffinePullback.sectionRingHom f.base E τ U V inside) =
        nativeIdeal E' qc' J V := by
    intro U V inside
    exact atlasPieceNativeIdeal_pullback P valid atlas hA f c d U V inside
  change nativeIdealPullbackMap f.base E E' qc qc' τ I J naturalI naturalJ image ≫
      nativeIdealInclusion E' qc' J naturalJ =
    (Scheme.Modules.pullback f.base).map (nativeIdealInclusion E qc I naturalI) ≫
      (SymmetricAlgebraAffinePullback.underlyingModuleIso f.base E qc τ).hom
  exact nativeIdealPullbackMap_inclusion f.base E E' qc qc' τ I J naturalI naturalJ image

/-- Flatness makes the already constructed full-source comparison invertible. -/
instance chartSourcePullbackMap_isIso {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c) [Flat f.base] :
    IsIso (chartSourcePullbackMap P valid atlas hA f c d) := by
  let Q := P.quantitySheaf valid atlas hA
  let E : T.base.Modules := Q.module T
  let E' : T'.base.Modules := Q.module T'
  let qc : IsQuasiCoherentModule E := P.quantitySheaf_quasiCoherent valid atlas hA T
  let qc' : IsQuasiCoherentModule E' := P.quantitySheaf_quasiCoherent valid atlas hA T'
  haveI : IsIso (Q.transition f) := P.quantitySheaf_isCartesian valid atlas hA f
  let τ : (Scheme.Modules.pullback f.base).obj E ≅ E' := asIso (Q.transition f)
  let c' := pullbackCommonChart valid.1 f c
  let d' := pullbackCommonLawChart P valid.1 f c d
  let I : ∀ U : T.base.affineOpens,
      Ideal (SymmetricAlgebra Γ(T.base, U.1) (E.val.obj (op U.1))) :=
    fun U => atlasPieceIdeal P valid atlas hA T c d U
  let J : ∀ V : T'.base.affineOpens,
      Ideal (SymmetricAlgebra Γ(T'.base, V.1) (E'.val.obj (op V.1))) :=
    fun V => atlasPieceIdeal P valid atlas hA T' c' d' V
  have naturalI : ∀ (U V : T.base.affineOpens) (inside : V.1 ≤ U.1),
      (I U).map ((SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op).hom = I V := by
    intro U V inside
    exact atlasPieceIdeal_restriction P valid atlas hA T c d U V inside
  have naturalJ : ∀ (U V : T'.base.affineOpens) (inside : V.1 ≤ U.1),
      (J U).map ((SymmetricAlgebraSheaf.presheaf E').map (homOfLE inside).op).hom = J V := by
    intro U V inside
    exact atlasPieceIdeal_restriction P valid atlas hA T' c' d' U V inside
  have image : ∀ (U : T.base.affineOpens) (V : T'.base.affineOpens)
      (inside : V.1 ≤ f.base ⁻¹ᵁ U.1),
      (nativeIdeal E qc I U).map (SymmetricAlgebraAffinePullback.sectionRingHom f.base E τ U V inside) =
        nativeIdeal E' qc' J V := by
    intro U V inside
    exact atlasPieceNativeIdeal_pullback P valid atlas hA f c d U V inside
  change IsIso (nativeIdealPullbackMap f.base E E' qc qc' τ I J naturalI naturalJ image)
  exact nativeIdealPullbackMap_isIso f.base E E' qc qc' τ I J naturalI naturalJ image

/-- Original chart residual sources are identified along flat structural
arrows; arbitrary arrows retain the comparison map without this assertion. -/
def chartSourcePullbackIso {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c) [Flat f.base] :
    (Scheme.Modules.pullback f.base).obj (chartSource P valid atlas hA T c d) ≅
      chartSource P valid atlas hA T' (pullbackCommonChart valid.1 f c)
        (pullbackCommonLawChart P valid.1 f c d) :=
  asIso (chartSourcePullbackMap P valid atlas hA f c d)

/-- The flat source isomorphism has the original full-source map as its hom. -/
theorem chartSourcePullbackIso_hom {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c) [Flat f.base] :
    (chartSourcePullbackIso P valid atlas hA f c d).hom =
      chartSourcePullbackMap P valid atlas hA f c d := rfl

/-- Pulling the original chart inclusion along a flat structural arrow
is monic. This follows from the constructed source isomorphism and inclusion
square, independently of a global preservation theorem for QC monomorphisms. -/
theorem chartInclusion_pullback_mono {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c) [Flat f.base] :
    Mono ((Scheme.Modules.pullback f.base).map (chartInclusion P valid atlas hA T c d)) := by
  exact mono_of_iso_inclusion_square
    ((Scheme.Modules.pullback f.base).map (chartInclusion P valid atlas hA T c d))
    (chartInclusion P valid atlas hA T' (pullbackCommonChart valid.1 f c)
      (pullbackCommonLawChart P valid.1 f c d))
    (chartSourcePullbackIso P valid atlas hA f c d) (chartAmbientPullbackIso P valid atlas hA f)
    (chartSourcePullbackMap_inclusion P valid atlas hA f c d)

end SHIGURE.StackQuantities.ResidualPieceSources
