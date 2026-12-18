import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionStages
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionRaised

/-! # Recovery in all degrees for the original complex of Construction 13.4 -/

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

/-- No finiteness is needed for the cochains of Construction 11.2.
The fixed part enters every degree, including that of vertices. -/
theorem recovers (b : ℕ) :
    Recovers ((P.relative H).X b) (fun a => (stage c P H a).X b)
      (fun a => (next c P H a).f b) (fun a => (atStage c P H a).f b) := by
  match b with
  | 0 =>
    exact raised.{_,_,max u v s r t} R.A P.vertices
      (U := fun a => (c.part a).vertices) (fun _ _ h => (c.inc h).1) c.vertices
  | 1 =>
    exact raised.{_,_,max u v s r t} (fun e : Edge V => R.A e.2.1) P.edges
      (U := fun a => (c.part a).edges) (fun _ _ h => (c.inc h).2.1) c.edges
  | 2 =>
    exact raised.{_,_,max u v s r t} (fun f : K.F => R.A (K.tgt f)) P.faces
      (U := fun a => (c.part a).faces) (fun _ _ h => (c.inc h).2.2.1) c.faces
  | 3 =>
    exact raised.{_,_,max u v s r t} (fun g : K.G => R.A (K.finish g)) P.triples
      (U := fun a => (c.part a).triples) (fun _ _ h => (c.inc h).2.2.2) c.triples
  | _ + 4 =>
    intro x _
    exact ⟨PUnit.unit,fun _ => Subsingleton.elim (α := PUnit) _ _,
      fun _ _ => Subsingleton.elim (α := PUnit) _ _⟩

end SHIGURE.Exhaustion
