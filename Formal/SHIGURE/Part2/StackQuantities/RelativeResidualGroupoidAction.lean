import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualGroupoidDescent
import Formal.SHIGURE.Part2.Schemes.StackAtlasGroupoidMonoCoherence
import Formal.SHIGURE.Part2.Schemes.StackAtlasGroupoidActionMorphism

/-! # The actual original residual atlas action

The constructed relation transport acquires unit and cocycle by the original
monic inclusion. It therefore generates the full action and source map.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualGroupoidSources
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor Opposite SchemeDescent
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open StackGeometry ResidualPieceSources ResidualGroupoidGeometry
universe u
/-- The quasi-coherent fibers hold the relation source transport and the ambient embedding
used for unit and cocycle. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- Undo the inverse ambient frame in a normalized inclusion square to obtain the original
equivariance equation. -/
private theorem unnormalize_inclusion {K : Type*} [Category* K]
    {A B C D : K} (θ : A ≅ B) (e : C ≅ D) (m : A ⟶ C) (n : B ⟶ D)
    (h : θ.hom ≫ (n ≫ e.inv) = m) : m ≫ e.hom = θ.hom ≫ n := by
  calc
    m ≫ e.hom = (θ.hom ≫ (n ≫ e.inv)) ≫ e.hom := congrArg (· ≫ e.hom) h.symm
    _ = θ.hom ≫ n := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The actual original global relation transport preserves the original
atlas inclusion into the ambient module. -/
theorem relationSourceIso_equivariant :
    (Q.map (AtlasGroupoid.source (representation P atlas hA)).op.toLoc).toFunctor.map
        (commonAtlasResidualMap P valid atlas hA) ≫
      (relationAmbientAction P valid atlas hA).hom
        (AtlasGroupoid.source (representation P atlas hA)) (AtlasGroupoid.target (representation P atlas hA))
        (AtlasGroupoid.universalIso (representation P atlas hA)).hom =
    (relationSourceIso P valid atlas hA).hom ≫
      (Q.map (AtlasGroupoid.target (representation P atlas hA)).op.toLoc).toFunctor.map
        (commonAtlasResidualMap P valid atlas hA) :=
  unnormalize_inclusion (relationSourceIso P valid atlas hA) (relationAmbientIso P valid atlas hA)
    (relationSourceMap P valid atlas hA)
    ((Q.map (AtlasGroupoid.target (representation P atlas hA)).op.toLoc).toFunctor.map (commonAtlasResidualMap P valid atlas hA))
    (relationSourceIso_inclusion P valid atlas hA)

/-- The original source transport has unit, by the proved monicity on the atlas. -/
theorem residualAtlasAction_unit :
    let R := representation P atlas hA
    let M := commonAtlasResidualModule P valid atlas hA
    let θ := relationSourceIso P valid atlas hA
    pullHom (F := Q) (M₁ := M) (M₂ := M) θ.hom (AtlasGroupoid.unit R) (𝟙 atlas.chart) (𝟙 atlas.chart)
      (AtlasGroupoid.unit_source R) (AtlasGroupoid.unit_target R) = 𝟙 _ :=
  StackAtlasGroupoidAction.unit_of_mono_embedding (representation P atlas hA)
    (commonAtlasResidualModule P valid atlas hA) (relationSourceIso P valid atlas hA)
    (relationAmbientAction P valid atlas hA) (commonAtlasResidualMap P valid atlas hA)
    (relationSourceIso_equivariant P valid atlas hA) (commonAtlasResidualMap_mono P valid atlas hA)

/-- The actual last composable-relation projection preserves the original source embedding. -/
theorem residualAtlasAction_last_mono :
    let R := representation P atlas hA
    Mono ((Q.map (pullback.snd (AtlasGroupoid.target R) (AtlasGroupoid.source R) ≫ AtlasGroupoid.target R).op.toLoc).toFunctor.map
      (commonAtlasResidualMap P valid atlas hA)) := by
  let R := representation P atlas hA
  haveI : Flat (AtlasGroupoid.source R) := ResidualGroupoidGeometry.source_flat P atlas hA
  haveI : Flat (AtlasGroupoid.target R) := ResidualGroupoidGeometry.target_flat P atlas hA
  exact commonAtlasResidualMap_flat_mono P valid atlas hA _ (by infer_instance)

/-- The original source transport has its actual composable-pair cocycle,
by the proved monicity after the original flat last projection. -/
theorem residualAtlasAction_cocycle :
    let R := representation P atlas hA
    let M := commonAtlasResidualModule P valid atlas hA
    let θ := relationSourceIso P valid atlas hA
    pullHom (F := Q) (M₁ := M) (M₂ := M) θ.hom (pullback.fst (AtlasGroupoid.target R) (AtlasGroupoid.source R))
        (pullback.fst (AtlasGroupoid.target R) (AtlasGroupoid.source R) ≫ AtlasGroupoid.source R)
        (pullback.fst (AtlasGroupoid.target R) (AtlasGroupoid.source R) ≫ AtlasGroupoid.target R) rfl rfl ≫
      pullHom (F := Q) (M₁ := M) (M₂ := M) θ.hom (pullback.snd (AtlasGroupoid.target R) (AtlasGroupoid.source R))
        (pullback.fst (AtlasGroupoid.target R) (AtlasGroupoid.source R) ≫ AtlasGroupoid.target R)
        (pullback.snd (AtlasGroupoid.target R) (AtlasGroupoid.source R) ≫ AtlasGroupoid.target R) pullback.condition.symm rfl =
      pullHom (F := Q) (M₁ := M) (M₂ := M) θ.hom (AtlasGroupoid.composition R)
        (pullback.fst (AtlasGroupoid.target R) (AtlasGroupoid.source R) ≫ AtlasGroupoid.source R)
        (pullback.snd (AtlasGroupoid.target R) (AtlasGroupoid.source R) ≫ AtlasGroupoid.target R)
        (AtlasGroupoid.composition_source R) (AtlasGroupoid.composition_target R) :=
  StackAtlasGroupoidAction.cocycle_of_mono_embedding (representation P atlas hA)
    (commonAtlasResidualModule P valid atlas hA) (relationSourceIso P valid atlas hA)
    (relationAmbientAction P valid atlas hA) (commonAtlasResidualMap P valid atlas hA)
    (relationSourceIso_equivariant P valid atlas hA) (residualAtlasAction_last_mono P valid atlas hA)

/-- The original full residual source and its constructed groupoid transport
generate the atlas action on every structural arrow. -/
def residualAtlasAction : StackAtlasModuleAction F atlas.point :=
  StackAtlasGroupoidAction.ofDescent (representation P atlas hA)
    (commonAtlasResidualModule P valid atlas hA) (relationSourceIso P valid atlas hA) hA.2.1
    (residualAtlasAction_unit P valid atlas hA) (residualAtlasAction_cocycle P valid atlas hA)

/-- The generated action retains exactly the constructed original atlas source. -/
def residualAtlasSourceIso : (residualAtlasAction P valid atlas hA).module ≅ commonAtlasResidualModule P valid atlas hA :=
  Iso.refl _

/-- The original inclusion and its single actual relation square construct
an equivariant morphism to the original ambient action. -/
def residualAtlasMap : StackAtlasModuleAction.Hom (residualAtlasAction P valid atlas hA) (relationAmbientAction P valid atlas hA) :=
  StackAtlasGroupoidAction.homOfEquivariant (representation P atlas hA)
    (commonAtlasResidualModule P valid atlas hA) (relationSourceIso P valid atlas hA) hA.2.1
    (residualAtlasAction_unit P valid atlas hA) (residualAtlasAction_cocycle P valid atlas hA)
    (relationAmbientAction P valid atlas hA) (commonAtlasResidualMap P valid atlas hA)
    (relationSourceIso_equivariant P valid atlas hA)

/-- On the original atlas, the generated equivariant map is the original
residual inclusion through the actual source comparison. -/
theorem residualAtlasMap_hom :
    (residualAtlasMap P valid atlas hA).hom =
      (residualAtlasSourceIso P valid atlas hA).hom ≫ commonAtlasResidualMap P valid atlas hA := by
  have h := StackAtlasGroupoidAction.homOfEquivariant_hom (representation P atlas hA)
    (commonAtlasResidualModule P valid atlas hA) (relationSourceIso P valid atlas hA) hA.2.1
    (residualAtlasAction_unit P valid atlas hA) (residualAtlasAction_cocycle P valid atlas hA)
    (relationAmbientAction P valid atlas hA) (commonAtlasResidualMap P valid atlas hA)
    (relationSourceIso_equivariant P valid atlas hA)
  exact h.trans (Category.id_comp _).symm

end SHIGURE.StackQuantities.ResidualGroupoidSources
