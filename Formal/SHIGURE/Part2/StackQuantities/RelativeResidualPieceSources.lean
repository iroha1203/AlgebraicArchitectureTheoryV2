import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualNativeIdeals
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualAffineIdeals

/-! # Native residual sources on original splitting charts

The affine ideals `atlasPieceIdeal` glue through `nativeIdealModule`.
Their source is constructed on each splitting piece before atlas descent.
-/

noncomputable section
namespace SHIGURE.StackQuantities.ResidualPieceSources
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualCharts ResidualAffineIdeals ResidualNativeIdeals
universe u

attribute [local irreducible] nativeIdealModule nativeIdealInclusion
  nativeIdealAffineEquiv nativeIdealModuleIsoOfEq
variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
  (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The actual source on one original splitting piece. This does not
assume that the original representable atlas itself is globally split. -/
def chartSource (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) : T.base.Modules := by
  let E : T.base.Modules := (P.quantitySheaf valid atlas hA).module T
  let hE : IsQuasiCoherentModule E := P.quantitySheaf_quasiCoherent valid atlas hA T
  let I : ∀ U : T.base.affineOpens,
      Ideal (SymmetricAlgebra Γ(T.base, U.1) (E.val.obj (op U.1))) :=
    fun U => atlasPieceIdeal P valid atlas hA T c d U
  have natural : ∀ (U V : T.base.affineOpens) (inside : V.1 ≤ U.1),
      (I U).map ((SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op).hom = I V := by
    intro U V inside
    exact atlasPieceIdeal_restriction P valid atlas hA T c d U V inside
  exact nativeIdealModule E hE I natural

end SHIGURE.StackQuantities.ResidualPieceSources
