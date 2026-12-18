import Formal.SHIGURE.Part4.DeformationsObstructions.LoopOrdered
import Formal.SHIGURE.Part4.DeformationsObstructions.BandEffective

/-! # Existence of gluing with fixed local objects in Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
  {D : Diagram.{u,v,t,r,z} U} (g : Transitions D)
  {A B : Region U} {i j k l : I}

/-- A global object with local identifications determines a unique
change of the reference arrows, even before assuming effectivity. -/
theorem from_global {x : D.G} (e : Identification D x) :
    ∃! a : Family D, correct g a = e.induced :=
  ⟨(correct g).symm e.induced,(correct g).apply_symm_apply _,
    fun _ h => (correct g).injective (h.trans ((correct g).apply_symm_apply _).symm)⟩

/-- For a fixed correction the ordered test is equivalent to realizing
that particular corrected system, under descent for objects. -/
theorem realizes (eff : Effective D) (a : Family D) :
    Ordered g a ↔ Realized (correct g a) :=
  (ordered_iff g a).trans ⟨eff _,Realized.coherent⟩

/-- Gluing without changing the local objects is possible precisely
when one can kill all the ordered expressions. -/
theorem gluing (eff : Effective D) :
    (∃ x : D.G, Nonempty (Identification D x)) ↔ ∃ a : Family D, Ordered g a := by
  constructor
  · rintro ⟨x,⟨e⟩⟩
    obtain ⟨a,h,_⟩ := from_global g e
    exact ⟨a,(realizes g eff a).mpr ⟨x,e,h.symm⟩⟩
  · rintro ⟨a,h⟩
    obtain ⟨x,e,_⟩ := (realizes g eff a).mp h
    exact ⟨x,⟨e⟩⟩

end SHIGURE.Banded.Loop
