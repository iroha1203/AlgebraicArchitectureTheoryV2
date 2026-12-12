import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedContext

/-! # Coefficient compatibility before specializing the two reducts -/

namespace SHIGURE.PolynomialRealizations.FixedShared

open CategoryTheory SemanticChanges NativeFixedReduct

/-- Theorems 7.6–7.7. The comparison of Construction 7.5 must give back
the ambient comparison after the two inclusions of Construction 7.4. -/
def ContextInclusionLaw {A B C D X Y : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D] [Category* X] [Category* Y]
    (a : A ⥤ X) (b : B ⥤ X) (c : C ⥤ Y) (d : D ⥤ Y)
    (P : A ⥤ B) (Q : C ⥤ D)
    (p : a ⋙ 𝟭 X = P ⋙ b) (q : c ⋙ 𝟭 Y = Q ⋙ d) (x : X) (y : Y)
    (F : A ⥤ C) (F' : B ⥤ D) (α : P ⋙ F' ≅ F ⋙ Q)
    (f : a.Fiber x ⥤ c.Fiber y) (f' : b.Fiber x ⥤ d.Fiber y)
    (iF : Functor.Fiber.fiberInclusion ⋙ F ≅ f ⋙ Functor.Fiber.fiberInclusion)
    (jF : Functor.Fiber.fiberInclusion ⋙ F' ≅ f' ⋙ Functor.Fiber.fiberInclusion)
    (α' : transport a b P (𝟭 X) p x ⋙ f' ≅ f ⋙ transport c d Q (𝟭 Y) q y) : Prop :=
  ∀ M, jF.hom.app ((transport a b P (𝟭 X) p x).obj M) ≫
    (α'.hom.app M).val = α.hom.app M.val ≫ Q.map (iF.hom.app M)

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
    (k : L ⋙ G = F ⋙ R) :
    ContextInclusionLaw a b p q L R l r d d' F G (eqToIso k)
      (transport a p F T s d ⋙ conjugateFiberMaps p e u)
      (transport b q G T t d ⋙ conjugateFiberMaps q e v)
      (Functor.isoWhiskerLeft (transport a p F T s d) (conjugateFiberInclusion p e u))
      (Functor.isoWhiskerLeft (transport b q G T t d) (conjugateFiberInclusion q e v))
      (compareRefixedRoutes p q R r e u v
        (transport a b L (𝟭 E) l d ⋙ transport b q G T t d)
        (transport a p F T s d) (eqToIso h)) := by
  intro M
  rw [eqToIso.hom, eqToHom_app]
  exact compareRefixedRoutes_castSquare p q R r e u v
    (transport a b L (𝟭 E) l d) (transport b q G T t d) (transport a p F T s d) h M

end SHIGURE.PolynomialRealizations.FixedShared
