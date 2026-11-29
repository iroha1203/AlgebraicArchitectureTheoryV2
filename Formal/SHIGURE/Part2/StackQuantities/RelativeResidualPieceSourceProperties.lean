import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualPieceSources
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualIdealTransport

/-! # Properties of the actual original-piece residual source

The source is generated from the original P. Each original common-cover
component retains its own splitting and label sets.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualPieceSources
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualCharts ResidualAffineIdeals ResidualIdealTransport ResidualNativeIdeals
universe u
attribute [local irreducible] nativeIdealModule nativeIdealInclusion
  nativeIdealAffineEquiv nativeIdealModuleIsoOfEq
variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
  (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The source module constructed from the given chart ideals is
quasi-coherent by gluing their restriction-compatible native submodules. -/
theorem chartSource_quasiCoherent (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) : IsQuasiCoherentModule (chartSource P valid atlas hA T c d) := by
  let E : T.base.Modules := (P.quantitySheaf valid atlas hA).module T
  let hE : IsQuasiCoherentModule E := P.quantitySheaf_quasiCoherent valid atlas hA T
  let I : ∀ U : T.base.affineOpens,
      Ideal (SymmetricAlgebra Γ(T.base, U.1) (E.val.obj (op U.1))) :=
    fun U => atlasPieceIdeal P valid atlas hA T c d U
  have natural : ∀ (U V : T.base.affineOpens) (inside : V.1 ≤ U.1),
      (I U).map ((SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op).hom = I V := by
    intro U V inside
    exact atlasPieceIdeal_restriction P valid atlas hA T c d U V inside
  change IsQuasiCoherentModule (nativeIdealModule E hE I natural)
  exact nativeIdealModule_quasiCoherent E hE I natural

end SHIGURE.StackQuantities.ResidualPieceSources
