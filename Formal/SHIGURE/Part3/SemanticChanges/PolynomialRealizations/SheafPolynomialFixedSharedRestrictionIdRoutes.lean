import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRestrictionFiberId
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedContext

/-! # Identity of restriction before specialization to the polynomial family -/

namespace SHIGURE.PolynomialRealizations.FixedShared

open CategoryTheory SemanticChanges NativeFixedReduct

/-- In Construction 7.5 the identity restriction gives identities on both
fixed fibers. Apply the equality of its two original routes before specializing
the comparison to models in Theorem 7.6. -/
theorem restrictionIdRoutes {A C E : Type*} [Category* A] [Category* C] [Category* E]
    (p : C ⥤ E) (P : C ⥤ C) (sq : p ⋙ 𝟭 E = P ⋙ p)
    {d d' : E} (e : d ≅ d')
    (lift : ∀ M : p.Fiber d, Σ M' : p.Fiber d',
      {i : M.val ≅ M'.val // p.map i.hom ≫ eqToHom M'.property = eqToHom M.property ≫ e.hom})
    (L : A ⥤ A) (F : A ⥤ p.Fiber d)
    (h : L ⋙ F = F ⋙ transport p p P (𝟭 E) sq d)
    (source : L = 𝟭 A) (target : transport p p P (𝟭 E) sq d' = 𝟭 _) (same : P = 𝟭 C)
    (M : A) :
    (F ⋙ conjugateFiberMaps p e lift).map (eqToHom (Functor.congr_obj source M)) =
      (compareRefixedRoutes p p P sq e lift lift (L ⋙ F) F (eqToIso h)).hom.app M ≫
        eqToHom (Functor.congr_obj target ((F ⋙ conjugateFiberMaps p e lift).obj M)) :=
  fiberRestrictionId p d' P sq L (F ⋙ conjugateFiberMaps p e lift)
    (Functor.isoWhiskerLeft F (conjugateFiberInclusion p e lift))
    source target same M ((compareRefixedRoutes p p P sq e lift lift (L ⋙ F) F (eqToIso h)).hom.app M)
    (compareRefixedRoutes_castSquare p p P sq e lift lift L F F h M)

end SHIGURE.PolynomialRealizations.FixedShared
