import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedContext

/-! # Coefficient compatibility before specializing the two reducts -/

namespace SHIGURE.PolynomialRealizations.FixedShared

open CategoryTheory SemanticChanges NativeFixedReduct

/-- For the supported contexts of Construction 7.5, the comparison
of Theorem 7.6 reads as the ordinary coefficient square before refixing. -/
theorem mixedTransport {A B C D E H : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D] [Category* E] [Category* H]
    (a : A ⥤ E) (b : B ⥤ E) (p : C ⥤ H) (q : D ⥤ H)
    (L : A ⥤ B) (R : C ⥤ D) (T : E ⥤ H) (F : A ⥤ C) (G : B ⥤ D)
    (l : a ⋙ 𝟭 E = L ⋙ b) (r : p ⋙ 𝟭 H = R ⋙ q)
    (s : a ⋙ T = F ⋙ p) (t : b ⋙ T = G ⋙ q)
    (d : E) {d' : H} (e : T.obj d ≅ d')
    (u : ∀ M : p.Fiber (T.obj d), Σ M' : p.Fiber d',
      {i : M.val ≅ M'.val // p.map i.hom ≫ eqToHom M'.property = eqToHom M.property ≫ e.hom})
    (v : ∀ M : q.Fiber (T.obj d), Σ M' : q.Fiber d',
      {i : M.val ≅ M'.val // q.map i.hom ≫ eqToHom M'.property = eqToHom M.property ≫ e.hom})
    (h : transport a b L (𝟭 E) l d ⋙ transport b q G T t d =
      transport a p F T s d ⋙ transport p q R (𝟭 H) r (T.obj d))
    (k : L ⋙ G = F ⋙ R) (M : a.Fiber d) :
    (Functor.isoWhiskerLeft (transport b q G T t d) (conjugateFiberInclusion q e v)).hom.app
          ((transport a b L (𝟭 E) l d).obj M) ≫
        ((compareRefixedRoutes p q R r e u v
          (transport a b L (𝟭 E) l d ⋙ transport b q G T t d)
          (transport a p F T s d) (eqToIso h)).hom.app M).val =
      (eqToIso k).hom.app M.val ≫ R.map
        ((Functor.isoWhiskerLeft (transport a p F T s d) (conjugateFiberInclusion p e u)).hom.app M) := by
  rw [eqToIso.hom, eqToHom_app]
  exact compareRefixedRoutes_castSquare p q R r e u v
    (transport a b L (𝟭 E) l d) (transport b q G T t d) (transport a p F T s d) h M

end SHIGURE.PolynomialRealizations.FixedShared
