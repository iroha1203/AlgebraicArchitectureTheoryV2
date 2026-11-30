import Formal.SHIGURE.Part2.Schemes.AffinePullHomComparison
import Formal.SHIGURE.Part2.Schemes.AffineOverlapRingDiagram
import Formal.SHIGURE.Part2.Schemes.AffineDescentAssociated

/-! # The geometric triple cocycle in affine scalar extensions -/

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite Scheme.Modules TensorProduct
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat SHIGURE.CoefficientDescent

noncomputable section

universe u

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

local notation "B₂" => B ⊗[A] B
local notation "B₃" => B ⊗[A] (B ⊗[A] B)

/-- The geometric quasi-coherent module pseudofunctor used by Appendix B.3. -/
private abbrev F := quasiCoherentModulesPseudofunctor
/-- The inclusion of the quasi-coherent fiber into all module sheaves in Appendix B.3. -/
private abbrev forget (X : Scheme.{u}) := (quasiCoherentModulesProperty.prop (.mk (op X))).ι

/-- The double tensor ring of the affine overlap in Appendix B.3. -/
private abbrev doubleRing (i : Fin 2) := affineDoubleRingHom A B i
/-- The right-associated triple tensor ring of Appendix B.3. -/
private abbrev tripleRing (i : Fin 3) := affineTripleRingHom A B i
/-- The ring map from the B.3 double overlap into an ordered pair of the triple overlap. -/
private abbrev pairRing (i j : Fin 3) := affinePairRingHom A B i j

/-- Extend the actual double-overlap scalar map to the specified pair of
positions in the triple tensor algebra. -/
def affineDescentPairScalarHom (D : AffineSingletonDescentData A B) (i j : Fin 3) :
    (ModuleCat.extendScalars (tripleRing (A := A) (B := B) i).hom).obj (affineDescentCoefficientModule D) ⟶
      (ModuleCat.extendScalars (tripleRing (A := A) (B := B) j).hom).obj (affineDescentCoefficientModule D) :=
  scalarExtensionPullHomAt (doubleRing (A := A) (B := B) 0).hom
    (doubleRing (A := A) (B := B) 1).hom (pairRing (A := A) (B := B) i j).hom
    (congrArg (fun k : CommRingCat.of B ⟶ CommRingCat.of B₃ => k.hom) (affinePairRingHom_comp_left A B i j))
    (congrArg (fun k : CommRingCat.of B ⟶ CommRingCat.of B₃ => k.hom) (affinePairRingHom_comp_right A B i j))
    (affineDescentScalarExtensionIso D).hom

/-- The pullback of the B.3 double transition along one of the ordered pair projections. -/
private abbrev geometricPair (D : AffineSingletonDescentData A B) (i j : Fin 3) :=
  pullHom (affineDoubleTransition A B (affineTildeDescentData D)).hom (affinePairProjection A B i j)
    (affineTripleProjection A B i) (affineTripleProjection A B j)
    (affinePairProjection_left A B i j) (affinePairProjection_right A B i j)

set_option maxHeartbeats 750000 in
/-- The original geometric pair transition is the associated module of its
scalar extension, with the original triple projection comparisons. -/
theorem affineDescentPairScalarHom_tilde (D : AffineSingletonDescentData A B) (i j : Fin 3) :
    (forget (Spec (CommRingCat.of B₃))).map (geometricPair D i j) =
      (tildePullbackIso (tripleRing (A := A) (B := B) i)).hom.app (affineDescentCoefficientModule D) ≫
      (tilde.functor (CommRingCat.of B₃)).map (affineDescentPairScalarHom D i j) ≫
      (tildePullbackIso (tripleRing (A := A) (B := B) j)).inv.app (affineDescentCoefficientModule D) :=
  affinePullHom_scalar_at (doubleRing (A := A) (B := B) 0) (doubleRing (A := A) (B := B) 1)
    (pairRing (A := A) (B := B) i j) (affinePairRingHom_comp_left A B i j) (affinePairRingHom_comp_right A B i j)
    (affineDoubleTransition A B (affineTildeDescentData D)).hom (affineDescentScalarExtensionIso D).hom
    (affineTildeDescentData_double_forget D)

/-- Reflect the three-chart cocycle after conjugating each B.3 transition by the associated
comparison. -/
private theorem reflect_conjugated_composition {C D E : Type*} [Category C] [Category D] [Category E]
    {ι : Type*} (G : C ⥤ D) [G.Faithful] (I : E ⥤ D) (X : ι → C) (Y : ι → E)
    (chart : ∀ i, I.obj (Y i) ≅ G.obj (X i))
    (m : ∀ i j, X i ⟶ X j) (g : ∀ i j, Y i ⟶ Y j)
    (geometry : ∀ i j k, g i j ≫ g j k = g i k)
    (reading : ∀ i j, I.map (g i j) = (chart i).hom ≫ G.map (m i j) ≫ (chart j).inv)
    (i j k : ι) : m i j ≫ m j k = m i k := by
  have h := (I.map_comp (g i j) (g j k)).symm.trans (congrArg I.map (geometry i j k))
  simp only [reading] at h
  apply G.map_injective
  rw [G.map_comp]
  apply (cancel_epi (chart i).hom).1
  apply (cancel_mono (chart k).inv).1
  simpa only [Category.assoc, (chart j).inv_hom_id_assoc] using h

/-- Unfold only the pair abbreviation when matching the original geometric cocycle. -/
private theorem geometricPair_comp (D : AffineSingletonDescentData A B) (i j k : Fin 3) :
    geometricPair D i j ≫ geometricPair D j k = geometricPair D i k := by
  unfold geometricPair
  with_reducible exact affineTensorCocycle A B (affineTildeDescentData D) i j k

/-- The scalar extensions of the original affine descent datum satisfy the
triple cocycle before choosing tensor coordinates for their modules. -/
theorem affineDescentPairScalarHom_cocycle (D : AffineSingletonDescentData A B) (i j k : Fin 3) :
    affineDescentPairScalarHom D i j ≫ affineDescentPairScalarHom D j k = affineDescentPairScalarHom D i k := by
  let G := tilde.functor (CommRingCat.of B₃)
  letI : G.Faithful := (tilde.fullyFaithfulFunctor (R := CommRingCat.of B₃)).faithful
  exact reflect_conjugated_composition G (forget (Spec (CommRingCat.of B₃)))
    (fun l => (ModuleCat.extendScalars (tripleRing (A := A) (B := B) l).hom).obj (affineDescentCoefficientModule D))
    (fun l => (F.map (affineTripleProjection A B l).op.toLoc).toFunctor.obj ((affineTildeDescentData D).obj ()))
    (fun l => (tildePullbackIso (tripleRing (A := A) (B := B) l)).app (affineDescentCoefficientModule D))
    (affineDescentPairScalarHom D) (geometricPair D)
    (geometricPair_comp D) (affineDescentPairScalarHom_tilde D) i j k

end

end SHIGURE.SchemeDescent
