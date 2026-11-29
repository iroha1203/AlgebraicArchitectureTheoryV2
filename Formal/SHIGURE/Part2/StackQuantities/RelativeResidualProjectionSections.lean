import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualLawAlgebra

/-! # Section naturality of the actual original quotient projection

The actual projection's transition square transports sections under both
structure morphisms and arbitrary scheme restriction. Diagram proofs are
performed with ordinary algebra families before the original source is inserted.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualOnStack
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
universe u

/-- Normalize a projection square by a natural direct-image identity comparison. -/
private theorem normalized_projection_square {C : Type*} [Category C]
    (H : C ⥤ C) (α : H ⟶ 𝟭 C) {A B A' B' V : C}
    (p : A ⟶ B) (q : A' ⟶ B') (a : A ⟶ H.obj A') (b : B ⟶ H.obj B')
    (s : B' ⟶ V) (square : p ≫ b = a ≫ H.map q) :
    p ≫ ((b ≫ α.app B') ≫ s) = (a ≫ α.app A') ≫ (q ≫ s) := by
  calc
    p ≫ ((b ≫ α.app B') ≫ s) = (p ≫ b) ≫ α.app B' ≫ s := by simp only [Category.assoc]
    _ = (a ≫ H.map q) ≫ α.app B' ≫ s := by rw [square]
    _ = (a ≫ α.app A') ≫ (q ≫ s) := by
      simpa only [Category.assoc, Functor.id_map] using
        congrArg (fun m => a ≫ m ≫ s) (α.naturality q)

section Families
variable {F : StackGeometry.SchemePF.{u}} (C D : QuasiCoherentAlgebraOnStack F)
    (π : ∀ T, (C.algebra T).algebraSheaf ⟶ (D.algebra T).algebraSheaf)
    (natural : ∀ {S T : CoGrothendieck F} (f : S ⟶ T),
      π T ≫ D.transition f = C.transition f ≫ (pushforwardAlgebra f.base).map (π S))
include natural

/-- A natural projection of actual algebra families commutes with structure-section maps. -/
private theorem projection_structure (T : Scheme.{u})
    {x y : F.obj (.mk (op T))} (h : x ⟶ y) (s : D.sections x) :
    π ⟨T,y⟩ ≫ (D.sectionsFunctor T).map h s =
      (C.sectionsFunctor T).map h (π ⟨T,x⟩ ≫ s) := by
  exact normalized_projection_square (pushforwardAlgebra (𝟙 T)) (pushforwardAlgebraId T).hom
    (π ⟨T,y⟩) (π ⟨T,x⟩) (C.transition ((CoGrothendieck.ι F T).map h))
    (D.transition ((CoGrothendieck.ι F T).map h)) s (natural _)

/-- The actual adjoint section comparison commutes with precomposition
by a family projection, using its genuine transition square. -/
private theorem projection_directImage {S T : Scheme.{u}} (f : S ⟶ T)
    (b : F.obj (.mk (op T))) (s : D.sections ((F.map f.op.toLoc).toFunctor.obj b)) :
    C.sectionDirectImageEquiv f b (π (CoGrothendieck.domainCartesianLift b f) ≫ s) =
      π ⟨T,b⟩ ≫ D.sectionDirectImageEquiv f b s := by
  rewrite [C.sectionDirectImageEquiv_apply, D.sectionDirectImageEquiv_apply]
  calc
    C.transition (CoGrothendieck.cartesianLift b f) ≫
        (pushforwardAlgebra f).map (π (CoGrothendieck.domainCartesianLift b f) ≫ s) ≫
          (pushforwardAlgebraUnitIso f).hom =
      (C.transition (CoGrothendieck.cartesianLift b f) ≫
        (pushforwardAlgebra f).map (π (CoGrothendieck.domainCartesianLift b f))) ≫
          (pushforwardAlgebra f).map s ≫ (pushforwardAlgebraUnitIso f).hom := by
            rw [Functor.map_comp]
            simp only [Category.assoc]
    _ = (π ⟨T,b⟩ ≫ D.transition (CoGrothendieck.cartesianLift b f)) ≫
        (pushforwardAlgebra f).map s ≫ (pushforwardAlgebraUnitIso f).hom := by rw [← natural]
    _ = _ := by simp only [Category.assoc]

/-- A natural projection of actual Cartesian algebra families respects
arbitrary scheme restriction of their actual sections. -/
private theorem projection_restrict {S T : Scheme.{u}} (f : S ⟶ T)
    (b : F.obj (.mk (op T))) (s : D.sections b) :
    π (CoGrothendieck.domainCartesianLift b f) ≫ D.restrictedSection f b s =
      C.restrictedSection f b (π ⟨T,b⟩ ≫ s) := by
  apply (C.sectionDirectImageEquiv f b).injective
  rewrite [projection_directImage C D π natural, D.restrictedSection_directImage,
    C.restrictedSection_directImage]
  exact (Category.assoc _ _ _).symm
end Families

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The actual original Law projection commutes with structural section transport. -/
theorem originalLawProjection_structure (T : Scheme.{u})
    {x y : F.obj (.mk (op T))} (h : x ⟶ y)
    (s : (originalLawAlgebra P valid atlas hA).sections x) :
    originalLawProjection P valid atlas hA ⟨T,y⟩ ≫
        ((originalLawAlgebra P valid atlas hA).sectionsFunctor T).map h s =
      ((P.symmetricAlgebra valid atlas hA).sectionsFunctor T).map h
        (originalLawProjection P valid atlas hA ⟨T,x⟩ ≫ s) :=
  projection_structure (P.symmetricAlgebra valid atlas hA) (originalLawAlgebra P valid atlas hA)
    (originalLawProjection P valid atlas hA) (originalLawProjection_natural P valid atlas hA) T h s

/-- The actual original Law projection commutes with arbitrary test-scheme restriction. -/
theorem originalLawProjection_restrict {S T : Scheme.{u}} (f : S ⟶ T)
    (b : F.obj (.mk (op T))) (s : (originalLawAlgebra P valid atlas hA).sections b) :
    originalLawProjection P valid atlas hA (CoGrothendieck.domainCartesianLift b f) ≫
        (originalLawAlgebra P valid atlas hA).restrictedSection f b s =
      (P.symmetricAlgebra valid atlas hA).restrictedSection f b
        (originalLawProjection P valid atlas hA ⟨T,b⟩ ≫ s) :=
  projection_restrict (P.symmetricAlgebra valid atlas hA) (originalLawAlgebra P valid atlas hA)
    (originalLawProjection P valid atlas hA) (originalLawProjection_natural P valid atlas hA) f b s

end SHIGURE.StackQuantities.ResidualOnStack
