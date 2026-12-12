import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRestrictionIdRoutes
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRestrictionNerveLaws

/-! # Identity of the refixed restriction on complete chains -/

namespace SHIGURE.PolynomialRealizations.FixedShared

open CategoryTheory SemanticChanges NativeFixedReduct

/-- In Theorem 7.7 apply the component equation of restrictionIdRoutes to
complete chains in the same two fibers supplied by Construction 7.5. -/
theorem restrictionIdNerve {A C E : Type*} [Category* A] [Category* C] [Category* E]
    (p : C ⥤ E) (P : C ⥤ C) (sq : p ⋙ 𝟭 E = P ⋙ p)
    {d d' : E} (e : d ≅ d')
    (lift : ∀ M : p.Fiber d, Σ M' : p.Fiber d',
      {i : M.val ≅ M'.val // p.map i.hom ≫ eqToHom M'.property = eqToHom M.property ≫ e.hom})
    (L : A ⥤ A) (F : A ⥤ p.Fiber d)
    (h : L ⋙ F = F ⋙ transport p p P (𝟭 E) sq d)
    (source : L = 𝟭 A) (target : transport p p P (𝟭 E) sq d' = 𝟭 _) (same : P = 𝟭 C)
    (n : ℕ) :
    NerveRestrictId (F ⋙ conjugateFiberMaps p e lift) source target
      (compareRefixedRoutes p p P sq e lift lift (L ⋙ F) F (eqToIso h)) n :=
  nerveRestrictId_of_components (F ⋙ conjugateFiberMaps p e lift) source target
    (compareRefixedRoutes p p P sq e lift lift (L ⋙ F) F (eqToIso h))
    (restrictionIdRoutes p P sq e lift L F h source target same) n

end SHIGURE.PolynomialRealizations.FixedShared
