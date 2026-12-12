import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRestrictionCompRoutes
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRestrictionNerveLaws

/-! # Composition of refixed restrictions on complete chains -/

namespace SHIGURE.PolynomialRealizations.FixedShared

open CategoryTheory SemanticChanges NativeFixedReduct

/-- Theorem 7.7, chain form of restrictionCompRoutes. The same supported
restriction equalities act on every vertex in the two strict fibers. -/
theorem restrictionCompNerve {A B C U V W E : Type*}
    [Category* A] [Category* B] [Category* C] [Category* U] [Category* V] [Category* W] [Category* E]
    (p : U ⥤ E) (q : V ⥤ E) (r : W ⥤ E)
    (P : V ⥤ U) (Q : W ⥤ V) (R : W ⥤ U)
    (s : q ⋙ 𝟭 E = P ⋙ p) (t : r ⋙ 𝟭 E = Q ⋙ q) (w : r ⋙ 𝟭 E = R ⋙ p)
    {d d' : E} (e : d ≅ d')
    (lp : ∀ M : p.Fiber d, Σ M' : p.Fiber d',
      {i : M.val ≅ M'.val // p.map i.hom ≫ eqToHom M'.property = eqToHom M.property ≫ e.hom})
    (lq : ∀ M : q.Fiber d, Σ M' : q.Fiber d',
      {i : M.val ≅ M'.val // q.map i.hom ≫ eqToHom M'.property = eqToHom M.property ≫ e.hom})
    (lr : ∀ M : r.Fiber d, Σ M' : r.Fiber d',
      {i : M.val ≅ M'.val // r.map i.hom ≫ eqToHom M'.property = eqToHom M.property ≫ e.hom})
    (I : B ⥤ A) (J : C ⥤ B) (K : C ⥤ A)
    (F : A ⥤ p.Fiber d) (G : B ⥤ q.Fiber d) (H : C ⥤ r.Fiber d)
    (a : I ⋙ F = G ⋙ transport q p P (𝟭 E) s d)
    (b : J ⋙ G = H ⋙ transport r q Q (𝟭 E) t d)
    (c : K ⋙ F = H ⋙ transport r p R (𝟭 E) w d)
    (source : J ⋙ I = K)
    (target : transport r q Q (𝟭 E) t d' ⋙ transport q p P (𝟭 E) s d' =
      transport r p R (𝟭 E) w d')
    (same : Q ⋙ P = R)
    (n : ℕ) :
    NerveRestrictComp (H ⋙ conjugateFiberMaps r e lr)
      (G ⋙ conjugateFiberMaps q e lq) (F ⋙ conjugateFiberMaps p e lp)
      J I K (transport r q Q (𝟭 E) t d') (transport q p P (𝟭 E) s d')
      (transport r p R (𝟭 E) w d') source target
      (compareRefixedRoutes r q Q t e lr lq (J ⋙ G) H (eqToIso b))
      (compareRefixedRoutes q p P s e lq lp (I ⋙ F) G (eqToIso a))
      (compareRefixedRoutes r p R w e lr lp (K ⋙ F) H (eqToIso c)) n :=
  nerveRestrictComp_of_components (H ⋙ conjugateFiberMaps r e lr)
      (G ⋙ conjugateFiberMaps q e lq) (F ⋙ conjugateFiberMaps p e lp)
      J I K (transport r q Q (𝟭 E) t d') (transport q p P (𝟭 E) s d')
      (transport r p R (𝟭 E) w d') source target
      (compareRefixedRoutes r q Q t e lr lq (J ⋙ G) H (eqToIso b))
      (compareRefixedRoutes q p P s e lq lp (I ⋙ F) G (eqToIso a))
      (compareRefixedRoutes r p R w e lr lp (K ⋙ F) H (eqToIso c))
    (restrictionCompRoutes p q r P Q R s t w e lp lq lr I J K F G H a b c source target same) n

end SHIGURE.PolynomialRealizations.FixedShared
