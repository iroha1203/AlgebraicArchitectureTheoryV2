import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualPieceSourceMaps
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualIdealTransport
import Formal.SHIGURE.Part2.Schemes.AffineSubmoduleGluingComparisons

/-! # Actual source comparisons between original common splittings -/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualPieceSources
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualCharts ResidualAffineIdeals ResidualIdealTransport ResidualNativeIdeals
universe u
attribute [local irreducible] nativeIdealInclusion
/-- Equality of two coefficient ideals on an affine open gives equality
of their images as submodules of the native algebra sections. -/
private theorem nativeSubmodule_eq_of_ideal_eq {X : Scheme.{u}} (E : X.Modules)
    (qc : IsQuasiCoherentModule E)
    (I J : ∀ U : X.affineOpens, Ideal (SymmetricAlgebra Γ(X, U.1) (E.val.obj (op U.1))))
    (U : X.affineOpens) (same : I U = J U) :
    nativeSubmodule E qc I U = nativeSubmodule E qc J U := by
  letI : Algebra Γ(X, U.1) ((SymmetricAlgebraSheaf.algebra E).right.val.obj (op U.1)) :=
    ((SymmetricAlgebraSheaf.algebra E).hom.val.app (op U.1)).hom.toAlgebra
  change ((I U).map (SymmetricAlgebraSheaf.affineSectionIso E qc U).toRingHom).restrictScalars Γ(X, U.1) =
    ((J U).map (SymmetricAlgebraSheaf.affineSectionIso E qc U).toRingHom).restrictScalars Γ(X, U.1)
  exact congrArg (fun K : Ideal (SymmetricAlgebra Γ(X, U.1) (E.val.obj (op U.1))) =>
    (K.map (SymmetricAlgebraSheaf.affineSectionIso E qc U).toRingHom).restrictScalars Γ(X, U.1)) same

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
  (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- Two splittings preserving the given operations and allowed inputs yield
isomorphic chart source modules, by equality of their affine coefficient ideals. -/
def chartSourceSplittingIso (T : CoGrothendieck F) (c c' : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (d' : CommonLawSplittingChart P T c')
    (hc : c.PreservesOperations) (hc' : c'.PreservesOperations)
    (hd : d.PreservesInputs) (hd' : d'.PreservesInputs) :
    chartSource P valid atlas hA T c d ≅ chartSource P valid atlas hA T c' d' := by
  let E : T.base.Modules := (P.quantitySheaf valid atlas hA).module T
  let hE : IsQuasiCoherentModule E := P.quantitySheaf_quasiCoherent valid atlas hA T
  let I : ∀ U : T.base.affineOpens,
      Ideal (SymmetricAlgebra Γ(T.base, U.1) (E.val.obj (op U.1))) :=
    fun U => atlasPieceIdeal P valid atlas hA T c d U
  have natural : ∀ (U V : T.base.affineOpens) (inside : V.1 ≤ U.1),
      (I U).map ((SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op).hom = I V := by
    intro U V inside
    exact atlasPieceIdeal_restriction P valid atlas hA T c d U V inside
  let J : ∀ U : T.base.affineOpens,
      Ideal (SymmetricAlgebra Γ(T.base, U.1) (E.val.obj (op U.1))) :=
    fun U => atlasPieceIdeal P valid atlas hA T c' d' U
  have naturalJ : ∀ (U V : T.base.affineOpens) (inside : V.1 ≤ U.1),
      (J U).map ((SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op).hom = J V := by
    intro U V inside
    exact atlasPieceIdeal_restriction P valid atlas hA T c' d' U V inside
  let C : T.base.Modules := algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra E)
  have hC : IsQuasiCoherentModule C := SymmetricAlgebraSheaf.isQuasiCoherent_algebra E hE
  let D : AffineSubmoduleData C := nativeSubmoduleData E hE I natural
  let D' : AffineSubmoduleData C := nativeSubmoduleData E hE J naturalJ
  have same : ∀ U, D.submodule U = D'.submodule U := by
    intro U
    change nativeSubmodule E hE I U = nativeSubmodule E hE J U
    exact nativeSubmodule_eq_of_ideal_eq E hE I J U
      (atlasPieceIdeal_splitting_independent P valid atlas hA T c c' d d' U hc hc' hd hd')
  change nativeIdealModule E hE I natural ≅ nativeIdealModule E hE J naturalJ
  unfold nativeIdealModule
  exact D.isoOfEq D' hC same

/-- The source comparison from the first valid splitting to the second
commutes with their maps into the common ambient symmetric-algebra module. -/
theorem chartSourceSplittingIso_inclusion (T : CoGrothendieck F) (c c' : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (d' : CommonLawSplittingChart P T c')
    (hc : c.PreservesOperations) (hc' : c'.PreservesOperations)
    (hd : d.PreservesInputs) (hd' : d'.PreservesInputs) :
    (chartSourceSplittingIso P valid atlas hA T c c' d d' hc hc' hd hd').hom ≫
      chartInclusion P valid atlas hA T c' d' = chartInclusion P valid atlas hA T c d := by
  let E : T.base.Modules := (P.quantitySheaf valid atlas hA).module T
  let hE : IsQuasiCoherentModule E := P.quantitySheaf_quasiCoherent valid atlas hA T
  let I : ∀ U : T.base.affineOpens,
      Ideal (SymmetricAlgebra Γ(T.base, U.1) (E.val.obj (op U.1))) :=
    fun U => atlasPieceIdeal P valid atlas hA T c d U
  have natural : ∀ (U V : T.base.affineOpens) (inside : V.1 ≤ U.1),
      (I U).map ((SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op).hom = I V := by
    intro U V inside
    exact atlasPieceIdeal_restriction P valid atlas hA T c d U V inside
  let J : ∀ U : T.base.affineOpens,
      Ideal (SymmetricAlgebra Γ(T.base, U.1) (E.val.obj (op U.1))) :=
    fun U => atlasPieceIdeal P valid atlas hA T c' d' U
  have naturalJ : ∀ (U V : T.base.affineOpens) (inside : V.1 ≤ U.1),
      (J U).map ((SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op).hom = J V := by
    intro U V inside
    exact atlasPieceIdeal_restriction P valid atlas hA T c' d' U V inside
  let C : T.base.Modules := algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra E)
  have hC : IsQuasiCoherentModule C := SymmetricAlgebraSheaf.isQuasiCoherent_algebra E hE
  let D : AffineSubmoduleData C := nativeSubmoduleData E hE I natural
  let D' : AffineSubmoduleData C := nativeSubmoduleData E hE J naturalJ
  have same : ∀ U, D.submodule U = D'.submodule U := by
    intro U
    change nativeSubmodule E hE I U = nativeSubmodule E hE J U
    exact nativeSubmodule_eq_of_ideal_eq E hE I J U
      (atlasPieceIdeal_splitting_independent P valid atlas hA T c c' d d' U hc hc' hd hd')
  change (D.isoOfEq D' hC same).hom ≫ nativeIdealInclusion E hE J naturalJ =
    nativeIdealInclusion E hE I natural
  unfold nativeIdealInclusion
  exact D.isoOfEq_hom_inclusion D' hC same

end SHIGURE.StackQuantities.ResidualPieceSources
