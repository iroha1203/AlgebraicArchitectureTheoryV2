import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRestrictionPasting
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorTransport

/-! # Identity comparison with a fixed target fiber -/

namespace SHIGURE.PolynomialRealizations.FixedShared

open CategoryTheory SemanticChanges NativeFixedReduct

/-- Lift refixedRestrictionId through the actual transport in Construction 7.5.
The restriction identities and inclusion comparison come from the supported
contexts and the coefficient change in Setting 7.1. -/
theorem fiberRestrictionId {B C E : Type*} [Category* B] [Category* C] [Category* E]
    (p : C ⥤ E) (d : E) (P : C ⥤ C) (sq : p ⋙ 𝟭 E = P ⋙ p)
    (L : B ⥤ B) (G : B ⥤ p.Fiber d) {I : B ⥤ C}
    (r : I ≅ G ⋙ Functor.Fiber.fiberInclusion)
    (source : L = 𝟭 B) (target : transport p p P (𝟭 E) sq d = 𝟭 _) (same : P = 𝟭 C)
    (A : B) (c : G.obj (L.obj A) ⟶ (transport p p P (𝟭 E) sq d).obj (G.obj A))
    {e : I.obj (L.obj A) = P.obj (I.obj A)}
    (square : r.hom.app (L.obj A) ≫ c.val = eqToHom e ≫ P.map (r.hom.app A)) :
    G.map (eqToHom (Functor.congr_obj source A)) =
      c ≫ eqToHom (Functor.congr_obj target (G.obj A)) := by
  apply Subtype.ext
  exact refixedRestrictionId P same (r.app (L.obj A)) (r.hom.app A) c.val
    (G.map (eqToHom (Functor.congr_obj source A))).val
    (fiberCastVal (Functor.congr_obj target (G.obj A))) square
    (refixMapCast (G := G) r (Functor.congr_obj source A))

end SHIGURE.PolynomialRealizations.FixedShared
