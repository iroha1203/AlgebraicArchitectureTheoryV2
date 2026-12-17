import Formal.SHIGURE.Part4.Ariadne.FiberSquareObjects
import Formal.SHIGURE.Part4.Ariadne.FiberSquareArrows

/-! # Recovering the entire endpoint fiber of a comparison -/

noncomputable section
namespace SHIGURE.Ariadne.Endpoint
open CategoryTheory Limits ConstrainedChanges

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  {P : A ⥤ B} {Q : C ⥤ D} (U : A ⥤ C) (V : B ⥤ D)
  (e : U ⋙ Q ≅ P ⋙ V) (k : B)

variable [U.Full] [U.Faithful] [V.Full] [V.Faithful]

/-- The comparison square transfers the full homotopy fiber. -/
theorem equivalence (b : Function.Bijective U.obj) :
    (transport U V e k).IsEquivalence where
  full := ⟨fun {x y} => (map_bijective U V e k x y).2⟩
  faithful := ⟨fun {x y} => (map_bijective U V e k x y).1⟩
  essSurj := ⟨fun y => by
    obtain ⟨x,h⟩ := (object_bijective U V e k b).2 y
    exact ⟨x,⟨eqToIso h⟩⟩⟩

end SHIGURE.Ariadne.Endpoint
