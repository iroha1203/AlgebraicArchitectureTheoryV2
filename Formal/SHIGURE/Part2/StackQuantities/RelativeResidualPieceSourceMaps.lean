import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualPieceSourceProperties

/-! # Actual original-piece source maps and affine recovery -/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualPieceSources
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualCharts ResidualAffineIdeals ResidualNativeIdeals
universe u
attribute [local irreducible] nativeIdealModule nativeIdealInclusion nativeIdealAffineEquiv
variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
  (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The source constructed from the given chart ideals maps into the
underlying symmetric-algebra module by its native ideal inclusion. -/
def chartInclusion (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) : chartSource P valid atlas hA T c d ⟶
      algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra ((P.quantitySheaf valid atlas hA).module T)) := by
  let E : T.base.Modules := (P.quantitySheaf valid atlas hA).module T
  let hE : IsQuasiCoherentModule E := P.quantitySheaf_quasiCoherent valid atlas hA T
  let I : ∀ U : T.base.affineOpens,
      Ideal (SymmetricAlgebra Γ(T.base, U.1) (E.val.obj (op U.1))) :=
    fun U => atlasPieceIdeal P valid atlas hA T c d U
  have natural : ∀ (U V : T.base.affineOpens) (inside : V.1 ≤ U.1),
      (I U).map ((SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op).hom = I V := by
    intro U V inside
    exact atlasPieceIdeal_restriction P valid atlas hA T c d U V inside
  change nativeIdealModule E hE I natural ⟶ algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra E)
  exact nativeIdealInclusion E hE I natural

/-- The chart source map into the ambient symmetric-algebra module is
monic, by the native ideal inclusion construction. -/
instance chartInclusion_mono (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) : Mono (chartInclusion P valid atlas hA T c d) := by
  let E : T.base.Modules := (P.quantitySheaf valid atlas hA).module T
  let hE : IsQuasiCoherentModule E := P.quantitySheaf_quasiCoherent valid atlas hA T
  let I : ∀ U : T.base.affineOpens,
      Ideal (SymmetricAlgebra Γ(T.base, U.1) (E.val.obj (op U.1))) :=
    fun U => atlasPieceIdeal P valid atlas hA T c d U
  have natural : ∀ (U V : T.base.affineOpens) (inside : V.1 ≤ U.1),
      (I U).map ((SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op).hom = I V := by
    intro U V inside
    exact atlasPieceIdeal_restriction P valid atlas hA T c d U V inside
  change Mono (nativeIdealInclusion E hE I natural)
  exact nativeIdealInclusion_mono E hE I natural

/-- The affine coefficient ideal of the given chart is linearly equivalent
to the sections of its glued source module on that affine open. -/
def chartSourceAffineEquiv (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (U : T.base.affineOpens) :
    (atlasPieceIdeal P valid atlas hA T c d U) ≃ₗ[Γ(T.base, U.1)]
      (chartSource P valid atlas hA T c d).val.obj (op U.1) := by
  let E : T.base.Modules := (P.quantitySheaf valid atlas hA).module T
  let hE : IsQuasiCoherentModule E := P.quantitySheaf_quasiCoherent valid atlas hA T
  let I : ∀ U : T.base.affineOpens,
      Ideal (SymmetricAlgebra Γ(T.base, U.1) (E.val.obj (op U.1))) :=
    fun U => atlasPieceIdeal P valid atlas hA T c d U
  have natural : ∀ (U V : T.base.affineOpens) (inside : V.1 ≤ U.1),
      (I U).map ((SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op).hom = I V := by
    intro U V inside
    exact atlasPieceIdeal_restriction P valid atlas hA T c d U V inside
  change (I U) ≃ₗ[T.base.presheaf.obj (op U.1)] (nativeIdealModule E hE I natural).val.obj (op U.1)
  exact nativeIdealAffineEquiv E hE I natural U

/-- Including a chart source section recovered from an ideal element gives
its image under the affine symmetric-algebra section comparison. -/
theorem chartSourceAffineEquiv_inclusion (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (U : T.base.affineOpens)
    (x : atlasPieceIdeal P valid atlas hA T c d U) :
    (chartInclusion P valid atlas hA T c d).val.app (op U.1)
      (chartSourceAffineEquiv P valid atlas hA T c d U x) =
      SymmetricAlgebraSheaf.affineSectionIso ((P.quantitySheaf valid atlas hA).module T)
        (P.quantitySheaf_quasiCoherent valid atlas hA T) U x := by
  let E : T.base.Modules := (P.quantitySheaf valid atlas hA).module T
  let hE : IsQuasiCoherentModule E := P.quantitySheaf_quasiCoherent valid atlas hA T
  let I : ∀ U : T.base.affineOpens,
      Ideal (SymmetricAlgebra Γ(T.base, U.1) (E.val.obj (op U.1))) :=
    fun U => atlasPieceIdeal P valid atlas hA T c d U
  have natural : ∀ (U V : T.base.affineOpens) (inside : V.1 ≤ U.1),
      (I U).map ((SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op).hom = I V := by
    intro U V inside
    exact atlasPieceIdeal_restriction P valid atlas hA T c d U V inside
  change (nativeIdealInclusion E hE I natural).val.app (op U.1)
      (nativeIdealAffineEquiv E hE I natural U x) = SymmetricAlgebraSheaf.affineSectionIso E hE U x
  exact nativeIdealAffineEquiv_inclusion E hE I natural U x

/-- Each original common-cover component retains its own label sets. -/
def commonPieceSource (i : atlas.cover.I₀) :
    quasiCoherentModulesPseudofunctor.obj (.mk (op (atlas.cover.X i))) := by
  let T_i : CoGrothendieck F := CoGrothendieck.domainCartesianLift atlas.point (atlas.cover.f i)
  let c_i : CommonSplittingChart B T_i := atlas.splitting i
  let d_i : CommonLawSplittingChart P T_i c_i := atlas.lawSplitting i
  let M_i : T_i.base.Modules := chartSource P valid atlas hA T_i c_i d_i
  have hM_i : IsQuasiCoherentModule M_i := chartSource_quasiCoherent P valid atlas hA T_i c_i d_i
  exact ⟨M_i, hM_i⟩

end SHIGURE.StackQuantities.ResidualPieceSources
