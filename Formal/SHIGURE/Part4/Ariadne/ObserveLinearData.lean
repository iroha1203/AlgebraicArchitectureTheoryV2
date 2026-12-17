import Formal.SHIGURE.Part4.Ariadne.ObserveInputRestriction
import Formal.SHIGURE.Part4.Ariadne.SpaceData

/-! # Vector spaces on the observed vertices alone

## Implementation notes

The additive local groups are the ones already used by LocalKernel.
Their scalar actions are supplied only on the observed vertices. A
module structure at every ambient vertex would exclude the additive
pullback case of Theorem 11.24. When the ambient data are linear the
same coordinates recover the spaces used by Space.
-/

noncomputable section
namespace SHIGURE.Ariadne.Observation
open CategoryTheory Quiver
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) (R : Selection p q X) (S : Set L.Candidate) (U : Closed K) (A : Set U.edges)
  (k : Type o) [Field k] (M : ∀ x : U.vertices, Module k (R.A x.val))

/-- Scalar action at a retained vertex. No module at any other vertex is needed. -/
abbrev scale {x : V} (hx : x ∈ U.vertices) (r : k) (z : R.A x) : R.A x :=
  letI : Module k (R.A x) := M ⟨x,hx⟩
  r • z

/-- Give a group of relative coordinates its vector space structure,
using modules only at the indices actually in the observed piece. -/
def relativeSpace {I : Type*} (B : I → Type*) [∀ i, AddCommGroup (B i)] (P W : Set I)
    (m : ∀ i : W, Module k (B i.val)) : Module k (Piece.Relative B P W) := by
  letI : ∀ i : W, Module k (B i.val) := m
  let D : Submodule k (Piece.Values B W) :=
    { (Piece.Relative B P W) with
      smul_mem' := fun r x hx => (Piece.mem_relative B P _).mpr fun i hi => by
        rw [Pi.smul_apply, (Piece.mem_relative B P _).mp hx i hi,smul_zero] }
  exact D.module

/-- Module of relative face cochains on the piece. -/
abbrev faceModule : Module k (LocalKernel.C2 L.P U R) :=
  relativeSpace k (fun f : K.F => R.A (K.tgt f)) L.P.faces U.faces
    (fun f => M ⟨K.tgt f.val,(U.face f.val f.property).2.1⟩)

/-- Module of relative edge cochains on the piece. -/
abbrev edgeModule : Module k (LocalKernel.C1 L.P U R) :=
  relativeSpace k (fun e : Edge V => R.A e.2.1) L.P.edges U.edges
    (fun e => M ⟨e.val.2.1,(U.edge e.val e.property).2⟩)

end SHIGURE.Ariadne.Observation
