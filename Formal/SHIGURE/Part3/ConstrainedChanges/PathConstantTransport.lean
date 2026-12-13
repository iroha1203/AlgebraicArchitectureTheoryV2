import Formal.SHIGURE.Part3.ConstrainedChanges.StateTransport

/-! # Constant families of state transports

A constant family preserves the domain inclusion of a state transport
over any indexing category, including the empty category.
-/

universe u v

namespace SHIGURE.ConstrainedChanges.TransportDomainExamples

open CategoryTheory CategoryTheory.Functor

noncomputable section

variable (B : Type u) [Category.{v} B]

/-- The same triangle as natural constant state functors over every coefficient object. -/
def constantTriangle (x : TransportTriangle (Type)) : TransportTriangle (B ⥤ Type) :=
  (TransportTriangle.map (Functor.const B)).obj x

/-- Genuine subset examples remain monic as coefficient-indexed subfunctors,
including when the indexing category is empty. -/
theorem constantTriangle_preserves_subobject (x : TransportTriangle (Type)) (hx : x.IsSubobject) :
    (constantTriangle B x).IsSubobject := by
  exact (state_subfunctor_iff_injective _).mpr (fun _ => (mono_iff_injective x.inclusion).mp hx)

end

end SHIGURE.ConstrainedChanges.TransportDomainExamples
