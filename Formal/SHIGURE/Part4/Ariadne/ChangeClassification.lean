import Formal.SHIGURE.Part4.Ariadne.ChangeInclusion
import Formal.SHIGURE.Part4.Ariadne.ChangeObstruction
import Formal.SHIGURE.Part4.Ariadne.ClassifyAction
import Formal.SHIGURE.Part4.Ariadne.ClassifyAutomorphisms

/-! # Classification in shifted coordinates in Theorem 11.5

## Implementation notes

Pass the actual equivalence to isomorphism classes and to automorphisms.
This keeps the vertex components of the inverse functor and permits
comparison of differences without choosing representatives of classes.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}


variable (H : Frame K R) (L : Layout K) (S : Set L.Candidate) (a : R.C1)

/-- The shifted equation is solvable precisely when the recentered class vanishes. -/
theorem anchored_iff (e : L.P.Fixed H) (c : H.Coherent) :
    Nonempty (Anchored H L S a) ↔ L.class2 S H (L.anchoredCycle H e c a) = 0 := by
  rw [L.anchored_obstruction, ← L.solution_iff]
  exact (anchorEquiv H L S a).symm.nonempty_congr

/-- Isomorphism classes of shifted solutions with the physical conditions. -/
abbrev AnchoredOrbit := Quotient (isIsomorphicSetoid (Anchored H L S a))

/-- Restore the actual repair on each isomorphism class. -/
def orbitEquiv : AnchoredOrbit H L S a ≃ Components H L S where
  toFun := Quotient.map (anchoredEquivalence H L S a).inverse.obj
    (fun _ _ ⟨f⟩ => ⟨(anchoredEquivalence H L S a).inverse.mapIso f⟩)
  invFun := Quotient.map (anchoredEquivalence H L S a).functor.obj
    (fun _ _ ⟨f⟩ => ⟨(anchoredEquivalence H L S a).functor.mapIso f⟩)
  left_inv x := Quotient.inductionOn x fun A =>
    Quotient.sound ⟨(anchoredEquivalence H L S a).counitIso.app A⟩
  right_inv x := Quotient.inductionOn x fun A =>
    Quotient.sound ⟨((anchoredEquivalence H L S a).unitIso.app A).symm⟩

/-- Evaluation of the orbit comparison on a shifted solution. -/
theorem orbitEquiv_mk (A : Anchored H L S a) :
    orbitEquiv H L S a ⟦A⟧ = ((anchoredEquivalence H L S a).inverse.obj A).component := rfl

/-- Based coordinates in degree one for the shifted groupoid. -/
def orbitH1 (A : Repair H L S) : AnchoredOrbit H L S a ≃ L.H1 S H :=
  (orbitEquiv H L S a).trans A.based.symm

/-- The degree-one class reads the difference after restoring the physical origin. -/
theorem orbitH1_mk (A : Repair H L S) (B : Anchored H L S a) :
    orbitH1 H L S a A ⟦B⟧ = ((anchoredEquivalence H L S a).inverse.obj B).gap A := rfl

/-- The actual group isomorphism on automorphisms. -/
def anchoredAut (A : Anchored H L S a) :
    Aut A ≃* Aut ((anchoredEquivalence H L S a).inverse.obj A) :=
  (anchoredEquivalence H L S a).fullyFaithfulInverse.autMulEquivOfFullyFaithful A

/-- The full degree-zero comparison on a shifted solution. -/
def anchoredAutH0 (A : Anchored H L S a) : Aut A ≃* Multiplicative (L.H0 R S) :=
  (anchoredAut H L S a A).trans (Repair.autH0Equiv _)

/-- Every vertex label, including those on forbidden edges, is preserved. -/
theorem anchoredAutH0_label (A : Anchored H L S a) (f : Aut A) :
    (anchoredAutH0 H L S a A f).toAdd.val = f.hom.b := rfl

end SHIGURE.Ariadne
