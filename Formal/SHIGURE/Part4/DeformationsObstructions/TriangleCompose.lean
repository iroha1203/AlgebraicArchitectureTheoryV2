import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleRead

/-! # Postcomposition on locally constant functions (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite
variable {R S : Type} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  [CommRing S] [TopologicalSpace S] [DiscreteTopology S] {A B : Opens Point}

/-- The values in a discrete ring may be changed by an arbitrary function.
This also applies to choices of representatives, which need not preserve sums. -/
def post (g : R → S) (f : (sections R).obj (op A)) :
    (sections S).obj (op A) :=
  TopCat.ofHom (show ContinuousMap A S from
    ⟨g ∘ value f, (continuous_of_discreteTopology (f := g)).comp
      ((IsLocallyConstant.iff_continuous _).mp (locally f))⟩)

/-- Evaluation of a pointwise operation. -/
theorem post_eval (g : R → S) (f : (sections R).obj (op A)) (x : A) :
    eval x (post g f) = g (eval x f) := rfl

/-- The operation commutes with every restriction. -/
theorem post_map (g : R → S) (f : (sections R).obj (op A)) (i : B ⟶ A) :
    (sections S).map i.op (post g f) = post g ((sections R).map i.op f) := rfl

end SHIGURE.Triangle
