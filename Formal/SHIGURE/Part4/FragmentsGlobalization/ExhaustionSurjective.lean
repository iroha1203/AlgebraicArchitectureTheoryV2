import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionStages
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionRaised

/-! # Every transition of the relative tower of Construction 13.4 is onto -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open CategoryTheory Quiver Ariadne Ariadne.LocalKernel
universe i j m n s
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
variable (c : Cover K) (P : Closed K) (H : Frame K R)

/-- At all four cell types extension by zero suffices, and beyond
the last term each transition is an identity. -/
theorem onto (a b : ℕ) : Function.Surjective ((next c P H a).f b) := by
  match b with
  | 0 =>
    exact raised_onto.{_,_,max u v s r t} R.A P.vertices
      (U := fun a => (c.part a).vertices) (fun _ _ h => (c.inc h).1) a
  | 1 =>
    exact raised_onto.{_,_,max u v s r t} (fun e : Edge V => R.A e.2.1) P.edges
      (U := fun a => (c.part a).edges) (fun _ _ h => (c.inc h).2.1) a
  | 2 =>
    exact raised_onto.{_,_,max u v s r t} (fun f : K.F => R.A (K.tgt f)) P.faces
      (U := fun a => (c.part a).faces) (fun _ _ h => (c.inc h).2.2.1) a
  | 3 =>
    exact raised_onto.{_,_,max u v s r t} (fun g : K.G => R.A (K.finish g)) P.triples
      (U := fun a => (c.part a).triples) (fun _ _ h => (c.inc h).2.2.2) a
  | _ + 4 => exact fun x => ⟨x,rfl⟩

end SHIGURE.Exhaustion
