import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsData
import Formal.SHIGURE.Part4.DoubleDescent.ContextNerveData

/-! # Edges of the actual declaration cover in Theorem 10.6

## Implementation notes

Allow a family of common refinements, one for each test. Both projections
use the same refinement and the comparison for successive inclusions
of the given presheaf.
-/

noncomputable section
namespace SHIGURE.Inclusion.Nerve
open CategoryTheory
universe u v w t a b c d u' v' w' t' a' b' c' d'
variable {C : Type u} [Preorder C] (F : Cᵒᵖ ⥤ Cat.{v,w}) (m : Meets C)
  {I : Type t} (U : I → C) {J : Type a} (V : J → C)

/-- Evaluate the indicated charts on the chosen refinements. -/
def vertices (i : J → I) (h : ∀ k, V k ≤ U (i k)) :
    Charts F U ⥤ Charts F V :=
  Functor.pi' fun k => Pi.eval (fun x => Fiber F (U x)) (i k) ⋙ res F (h k)

/-- The edge from the second selected vertex to the first on each refinement. -/
def testEdge (i j : J → I) (h : ∀ k, V k ≤ m.inter (U (i k)) (U (j k))) :
    Transition.Edge (source F m U) (target F m U)
      (vertices F U V j (fun k => (h k).trans (m.right _ _)))
      (vertices F U V i (fun k => (h k).trans (m.left _ _))) where
  restrict := Functor.pi' fun k =>
    Pi.eval (fun x : I × I => Fiber F (m.inter (U x.1) (U x.2))) (i k, j k) ⋙ res F (h k)
  comparison := ⟨NatIso.pi' fun k =>
      Functor.isoWhiskerLeft (Pi.eval (fun x => Fiber F (U x)) (j k))
        (eqToIso (res_comp F (m.right _ _) (h k)).symm),
    NatIso.pi' fun k =>
      Functor.isoWhiskerLeft (Pi.eval (fun x => Fiber F (U x)) (i k))
        (eqToIso (res_comp F (m.left _ _) (h k)).symm)⟩

/-- Evaluation agrees with the arrow restriction used by Definition 10.2. -/
theorem testEdge_pull (i j : J → I) (h : ∀ k, V k ≤ m.inter (U (i k)) (U (j k)))
    (X : Raw F m U) (k : J) :
    ((testEdge F m U V i j h).pull X).hom k = pull F (edge X (i k) (j k)).hom (h k) := by
  simp only [Transition.Edge.pull, Transition.Change.move_iso_hom, testEdge,
    Pi.comp_apply, NatIso.pi'_hom, NatTrans.pi'_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, eqToIso.hom, eqToHom_app, NatIso.pi'_inv,
    Functor.isoWhiskerLeft_inv, eqToIso.inv]
  rfl

end SHIGURE.Inclusion.Nerve
