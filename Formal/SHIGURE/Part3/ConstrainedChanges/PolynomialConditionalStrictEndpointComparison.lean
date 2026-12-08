import Formal.SHIGURE.Part3.ConstrainedChanges.StrictConditionalFamily

/-! # The displayed endpoint comparison between strict solutions is the identity -/

namespace SHIGURE.ConstrainedChanges

open CategoryTheory

/-- The equation of the fixed-endpoint fiber forces every strict
comparison to act by the identity on the displayed fixed endpoint.
The equalities are those already stored by the strict objects. -/
theorem strictEndpointComparison_displayed_identity
    {C M : Type*} [Groupoid C] [Category M] (F : C ⥤ M) (a : M)
    {x y : StrictEndpointFiber F a} (f : x ⟶ y) :
    ∃ (hx : F.obj x.obj.fst = a) (hy : F.obj y.obj.fst = a),
      eqToHom hx.symm ≫ F.map f.hom.fst ≫ eqToHom hy = 𝟙 a := by
  obtain ⟨hx, xIso⟩ := x.property
  obtain ⟨hy, yIso⟩ := y.property
  have law := endpointFiber_hom_condition F a f.hom
  rw [xIso, yIso] at law
  refine ⟨hx, hy, ?_⟩
  calc
    _ = eqToHom hx.symm ≫ eqToHom hx := congrArg (fun g => eqToHom hx.symm ≫ g) law
    _ = 𝟙 a := by simp

end SHIGURE.ConstrainedChanges
