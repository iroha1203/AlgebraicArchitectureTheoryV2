import Formal.SHIGURE.Part2.StackQuantities.RelativeSymmetricAlgebra
import Formal.SHIGURE.Part2.StackQuantities.SymmetricAlgebraModuleComparisons
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualPieceSourcePullback

/-! # The actual symmetric-algebra ambient family for original residual sources

The ambient is the original generated symmetric algebra family, with its
native reconstruction comparisons. No ambient compatibility is an input.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualPieceSources
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
universe u

/-- Inverse reconstruction frames carry an original inclusion square into the native ambient
comparison. -/
private theorem inverse_frame_square {K : Type*} [Category* K]
    {A B C D : K} (a : A ≅ B) (b : C ≅ D) (m : A ⟶ C) (n : B ⟶ D)
    (square : a.hom ≫ n = m ≫ b.hom) : n ≫ b.inv = a.inv ≫ m := by
  apply (cancel_epi a.hom).1
  calc
    a.hom ≫ (n ≫ b.inv) = (a.hom ≫ n) ≫ b.inv := (Category.assoc _ _ _).symm
    _ = (m ≫ b.hom) ≫ b.inv := congrArg (· ≫ b.inv) square
    _ = m := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = a.hom ≫ (a.inv ≫ m) := (Iso.hom_inv_id_assoc a m).symm

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The ambient is the actual underlying module of the original quantity
symmetric algebra family. -/
def residualAmbientFamily : ModuleOnStackData F :=
  algebraModuleOnStack (P.symmetricAlgebra valid atlas hA)

/-- The original groupoid-valued atlas and generated algebra provide all
ambient QC, Cartesian, and identity/composition properties. -/
theorem residualAmbientFamily_properties :
    (residualAmbientFamily P valid atlas hA).IsQuasiCoherent ∧
    (residualAmbientFamily P valid atlas hA).IsCartesian ∧
    (residualAmbientFamily P valid atlas hA).IsCoherent :=
  algebraModuleOnStack_properties (P.symmetricAlgebra valid atlas hA) hA.2.1

/-- The actual reconstructed ambient recovers the native symmetric
algebra on every original test scheme. -/
def residualAmbientIso (T : CoGrothendieck F) :
    (residualAmbientFamily P valid atlas hA).module T ≅
      algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra ((P.quantitySheaf valid atlas hA).module T)) := by
  let Q := P.quantitySheaf valid atlas hA
  let qc : Q.IsQuasiCoherent := P.quantitySheaf_quasiCoherent valid atlas hA
  let cart : Q.IsCartesian := (P.quantitySheaf_cartesian valid atlas hA).1
  let coh : Q.IsCoherent := (P.quantitySheaf_cartesian valid atlas hA).2
  change algebraUnderlyingModule ((Q.symmetricAlgebra qc cart coh).algebra T).algebraSheaf ≅
    algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra (Q.module T))
  exact (algebraUnderlyingFunctor T.base).mapIso (Q.symmetricAlgebra_sheafIso qc cart coh T)

/-- The native symmetric comparison and original ambient transition agree
through the actual reconstruction isomorphisms. -/
theorem residualAmbientIso_transition {T T' : CoGrothendieck F} (f : T' ⟶ T) :
    (Scheme.Modules.pullback f.base).map (residualAmbientIso P valid atlas hA T).hom ≫
      (chartAmbientPullbackIso P valid atlas hA f).hom =
    (residualAmbientFamily P valid atlas hA).transition f ≫
      (residualAmbientIso P valid atlas hA T').hom := by
  let Q := P.quantitySheaf valid atlas hA
  let qc : Q.IsQuasiCoherent := P.quantitySheaf_quasiCoherent valid atlas hA
  let cart : Q.IsCartesian := (P.quantitySheaf_cartesian valid atlas hA).1
  let coh : Q.IsCoherent := (P.quantitySheaf_cartesian valid atlas hA).2
  haveI : IsIso (Q.transition f) := cart f
  change (Scheme.Modules.pullback f.base).map ((algebraUnderlyingFunctor T.base).map
      (Q.symmetricAlgebra_sheafIso qc cart coh T).hom) ≫
      (SymmetricAlgebraAffinePullback.underlyingModuleIso f.base (Q.module T) (qc T)
        (asIso (Q.transition f))).hom =
    (algebraModuleOnStack (Q.symmetricAlgebra qc cart coh)).transition f ≫
      (algebraUnderlyingFunctor T'.base).map (Q.symmetricAlgebra_sheafIso qc cart coh T').hom
  exact Q.symmetricAlgebra_module_transition qc cart coh f

/-- The inverse reconstruction frames carry original native inclusions
through the actual ambient transition. -/
theorem residualAmbientIso_transition_inv {T T' : CoGrothendieck F} (f : T' ⟶ T) :
    (chartAmbientPullbackIso P valid atlas hA f).hom ≫ (residualAmbientIso P valid atlas hA T').inv =
      (Scheme.Modules.pullback f.base).map (residualAmbientIso P valid atlas hA T).inv ≫
        (residualAmbientFamily P valid atlas hA).transition f :=
  inverse_frame_square ((Scheme.Modules.pullback f.base).mapIso (residualAmbientIso P valid atlas hA T))
    (residualAmbientIso P valid atlas hA T') ((residualAmbientFamily P valid atlas hA).transition f)
    (chartAmbientPullbackIso P valid atlas hA f).hom (residualAmbientIso_transition P valid atlas hA f)

/-- The original chart ideal inclusion lands in the actual generated
ambient algebra module through its constructed reconstruction isomorphism. -/
def chartInclusionToAmbient (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) : chartSource P valid atlas hA T c d ⟶
      (residualAmbientFamily P valid atlas hA).module T :=
  chartInclusion P valid atlas hA T c d ≫ (residualAmbientIso P valid atlas hA T).inv

/-- The actual reconstructed chart inclusion remains a native monomorphism. -/
instance chartInclusionToAmbient_mono (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) : Mono (chartInclusionToAmbient P valid atlas hA T c d) := by
  unfold chartInclusionToAmbient
  infer_instance

end SHIGURE.StackQuantities.ResidualPieceSources
