import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterDatumFrame

/-! # Glue the parameter into the generated C2 carrier itself -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise

open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite SchemeDescent RealizationFamilies

variable {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    {N : quasiCoherentModulesPseudofunctor.obj (.mk (op X))}
    {C : FppfModuleDescentData cover}
    (ε : (fppfModuleComparison cover).obj N ≅ C)
    (h : (fppfModuleComparison cover).obj (parameterFreeQC X) ⟶ C)

/-- Fully faithful module descent maps the original source into exactly
the global carrier with the specified comparison counit. -/
def gluedParameterDatumMap : Marked.freeModuleSheaf X 1 ⟶ N.obj :=
  ((fppfModuleComparison_fullyFaithful cover).preimage (h ≫ ε.inv)).hom

/-- The actual pullback of the global map recovers the input descent
morphism after the same C2 comparison counit. -/
theorem gluedParameterDatumMap_recovers (r : cover.I₀) :
    (Scheme.Modules.pullback (cover.f r)).map (gluedParameterDatumMap cover ε h) ≫
      (ε.hom.hom r).hom = (h.hom r).hom := by
  let comp := fppfModuleComparison cover
  let ff := fppfModuleComparison_fullyFaithful cover
  have eq : comp.map (ff.preimage (h ≫ ε.inv)) ≫ ε.hom = h := by
    rw [ff.map_preimage, Category.assoc, ε.inv_hom_id, Category.comp_id]
  exact congrArg (fun (k : comp.obj (parameterFreeQC X) ⟶ C) => (k.hom r).hom) eq

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
