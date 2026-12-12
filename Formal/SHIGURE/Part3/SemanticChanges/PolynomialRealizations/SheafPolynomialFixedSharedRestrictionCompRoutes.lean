import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedContext
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRestrictionPasting

/-! # Composition of the two refixed comparison squares -/

namespace SHIGURE.PolynomialRealizations.FixedShared

open CategoryTheory SemanticChanges NativeFixedReduct

/-- Paste the three comparison squares of Construction 7.5 in the original
target category. The source and target composites are the identities of
restriction functors supplied by the supported context diagram of Theorem 7.6. -/
theorem restrictionCompRoutes {A B C U V W E : Type*}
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
    (M : C) :
    (F ⋙ conjugateFiberMaps p e lp).map (eqToHom (Functor.congr_obj source M)) ≫
        (compareRefixedRoutes r p R w e lr lp (K ⋙ F) H (eqToIso c)).hom.app M =
      (compareRefixedRoutes q p P s e lq lp (I ⋙ F) G (eqToIso a)).hom.app (J.obj M) ≫
        (transport q p P (𝟭 E) s d').map ((compareRefixedRoutes r q Q t e lr lq (J ⋙ G) H (eqToIso b)).hom.app M) ≫
        eqToHom (Functor.congr_obj target ((H ⋙ conjugateFiberMaps r e lr).obj M)) := by
  let u := Functor.isoWhiskerLeft F (conjugateFiberInclusion p e lp)
  let v := Functor.isoWhiskerLeft G (conjugateFiberInclusion q e lq)
  let w' := Functor.isoWhiskerLeft H (conjugateFiberInclusion r e lr)
  let h := Functor.congr_obj source M
  apply Subtype.ext
  exact refixedRestrictionComp P Q R same (u.app (I.obj (J.obj M))) (u.hom.app (K.obj M))
    (v.hom.app (J.obj M)) (w'.hom.app M)
    ((compareRefixedRoutes q p P s e lq lp (I ⋙ F) G (eqToIso a)).hom.app (J.obj M)).val
    ((compareRefixedRoutes r q Q t e lr lq (J ⋙ G) H (eqToIso b)).hom.app M).val
    ((compareRefixedRoutes r p R w e lr lp (K ⋙ F) H (eqToIso c)).hom.app M).val
    ((F ⋙ conjugateFiberMaps p e lp).map (eqToHom h)).val
    (fiberCastVal (Functor.congr_obj target ((H ⋙ conjugateFiberMaps r e lr).obj M)))
    (compareRefixedRoutes_castSquare q p P s e lq lp I F G a (J.obj M))
    (compareRefixedRoutes_castSquare r q Q t e lr lq J G H b M)
    (compareRefixedRoutes_castSquare r p R w e lr lp K F H c M)
    (refixMapCast (G := F ⋙ conjugateFiberMaps p e lp) u h)

end SHIGURE.PolynomialRealizations.FixedShared
