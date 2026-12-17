import Formal.SHIGURE.Part4.DeformationsObstructions.BandEffective

/-! # Why existence of a global object needs effectivity -/

noncomputable section
namespace SHIGURE.Banded
open Cech CategoryTheory
universe u v w t r z
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}

namespace Test

/-- Cover a pair of points by its two proper singletons. -/
def separate (i : Fin 2) : Set (Fin 2) := {i}

/-- Trivial groupoid on the proper regions and the empty groupoid on
the whole. There are no global objects to restrict. -/
def missing : Diagram.{0,0,0,0,0} separate where
  G := Empty
  Obj _ := Unit
  cat _ := {
    Hom := fun _ _ => Unit
    id := fun _ => ()
    comp := fun _ _ => ()
    id_comp := fun _ => Subsingleton.elim _ _
    comp_id := fun _ => Subsingleton.elim _ _
    assoc := fun _ _ _ => rfl
    inv := fun _ => ()
    inv_comp := fun _ => rfl
    comp_inv := fun _ => rfl }
  obj _ := ()
  cut := fun {_ _} _ {_ _} f => f
  cut_id _ _ := rfl
  cut_comp := fun {_ _} _ {_ _ _} _ _ => rfl
  cut_self _ := rfl
  cut_cut := fun {_ _ _} _ _ {_ _} _ => rfl

/-- The given family satisfies all descent equations. -/
def trivialArrows : Transitions missing := fun _ => ()

/-- Every triple composite equals the direct transition. -/
theorem trivial_coherent : trivialArrows.Coherent := fun _ => rfl

/-- Yet there can be no realization. -/
theorem ineffective : ¬ Effective missing := by
  intro eff
  obtain ⟨x,_⟩ := eff trivialArrows trivial_coherent
  exact Empty.elim x

end Test

end SHIGURE.Banded
