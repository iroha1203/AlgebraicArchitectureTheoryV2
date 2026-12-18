import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleCompose

/-! # Morphisms on locally constant ring sheaves (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite
variable {R S : Type} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  [CommRing S] [TopologicalSpace S] [DiscreteTopology S] {A B : Opens Point}

/-- Apply a ring homomorphism pointwise. -/
def push (p : R →+* S) : sections R ⟶ sections S where
  app X := CommRingCat.ofHom {
    toFun := post p
    map_zero' := ext fun _ => map_zero p
    map_one' := ext fun _ => map_one p
    map_add' f g := ext fun x => map_add p (eval x f) (eval x g)
    map_mul' f g := ext fun x => map_mul p (eval x f) (eval x g) }
  naturality _ _ i := by
    apply CommRingCat.hom_ext
    exact RingHom.ext fun _ => rfl

/-- The map is computed on each value separately. -/
theorem push_eval (p : R →+* S) (f : (sections R).obj (op A)) (x : A) :
    eval x ((push p).app (op A) f) = p (eval x f) := rfl

/-- A set-theoretic section suffices for the surjection on all opens. -/
theorem push_onto (p : R →+* S) (h : Function.Surjective p) (X : (Opens Point)ᵒᵖ) :
    Function.Surjective ((push p).app X) := by
  obtain ⟨g,hg⟩ := h.hasRightInverse
  exact fun f => ⟨post g f,ext fun x => hg (eval x f)⟩

end SHIGURE.Triangle
