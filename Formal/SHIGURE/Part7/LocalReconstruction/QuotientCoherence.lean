import Formal.SHIGURE.Part7.LocalReconstruction.QuotientTransitions
import Formal.SHIGURE.Part7.LocalReconstruction.QuotientBaseChange

/-! # Unit and composition of coefficient change on equation carriers

## Implementation notes

The canonical comparisons on the quotient rings send the class of an
ambient expression to the class of that same expression. We compute the
comparison maps before proving equality of functors, so the result also
specifies all maps on coordinates. Naturality of the inverse reconstruction
functors then supplies the same unit and composition on the local tables.
-/

universe u

namespace SHIGURE.Reconstruction.Equation

open CategoryTheory MvPolynomial

noncomputable section

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

namespace Presentation

/-- Theorem 22.2a(3). The unit law holds for every quotient arrow. -/
theorem coefficients_id (R : Type u) [CommRing R] :
    coefficients (RingHom.id R) = 𝟭 (Presentation R) := by
  refine CategoryTheory.Functor.ext change_id ?_
  intro P Q f
  change changeHom (RingHom.id R) f =
    (transition P.change_id).comp (f.comp (transition Q.change_id.symm))
  apply changeHom_ext
  intro q
  rw [changeHom_mapCoord, AlgHom.comp_apply, AlgHom.comp_apply,
    (Q.transition_id Q.change_id q).2, (P.transition_id P.change_id _).1]

/-- Theorem 22.2a(3). Successive scalar extensions equal extension along
the composite on objects and all quotient homomorphisms. -/
theorem coefficients_comp (φ : R →+* S) (ψ : S →+* T) :
    coefficients φ ⋙ coefficients ψ = coefficients (ψ.comp φ) := by
  refine CategoryTheory.Functor.ext (fun P => P.change_comp φ ψ) ?_
  intro P Q f
  change changeHom ψ (changeHom φ f) =
    (transition (P.change_comp φ ψ)).comp
      ((changeHom (ψ.comp φ) f).comp (transition (Q.change_comp φ ψ).symm))
  apply ((Q.change φ).change ψ).hom_ext
  intro j
  rw [← (Q.change φ).mapCoord_X ψ j, ← Q.mapCoord_X φ j, changeHom_mapCoord,
    changeHom_mapCoord, AlgHom.comp_apply, AlgHom.comp_apply, (Q.transition_comp φ ψ (Q.change_comp φ ψ) _).2,
    changeHom_mapCoord, (P.transition_comp φ ψ (P.change_comp φ ψ) _).1]

end Presentation

namespace Domain

/-- The local coefficient functor is intertwined with actual extension of quotient maps. -/
theorem coefficients_eq (φ : R →+* S) :
    coefficients φ = assembly R ⋙ Presentation.coefficients φ ⋙ reading S := by
  rw [← reading_coefficients, ← Functor.assoc, assembly_reading, Functor.id_comp]

/-- The local unit comparison recovers all membership tables and solution graphs. -/
theorem coefficients_id (R : Type u) [CommRing R] :
    coefficients (RingHom.id R) = 𝟭 (Domain R) := by
  rw [coefficients_eq, Presentation.coefficients_id, Functor.id_comp, assembly_reading]

/-- The local composition comparison agrees with the one on semantic arrows. -/
theorem coefficients_comp (φ : R →+* S) (ψ : S →+* T) :
    coefficients φ ⋙ coefficients ψ = coefficients (ψ.comp φ) := by
  rw [coefficients_eq φ, coefficients_eq ψ, coefficients_eq (ψ.comp φ), Functor.assoc,
    Functor.assoc, ← Functor.assoc (reading S) (assembly S), reading_assembly, Functor.id_comp,
    ← Functor.assoc (Presentation.coefficients φ) (Presentation.coefficients ψ),
    Presentation.coefficients_comp]

end Domain

end

end SHIGURE.Reconstruction.Equation
