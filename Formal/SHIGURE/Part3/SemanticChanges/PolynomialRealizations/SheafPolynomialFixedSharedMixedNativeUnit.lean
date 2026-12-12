import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedMixedTransportUnit
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedTransportUnit

/-! # Unit compatibility from the common map on the fixed datum -/

namespace SHIGURE.PolynomialRealizations.FixedShared

open CategoryTheory SemanticChanges NativeFixedReduct

/-- Theorem 7.6. The two reducts must carry their units over the shared
unit of Setting 7.1. Use that agreement to generate the two strict lifts. -/
theorem mixedNativeUnit {A B E : Type*} [Category* A] [Category* B] [Category* E]
    (a : A ⥤ E) (b : B ⥤ E) (L : A ⥤ B) (T : E ⥤ E) (F : A ⥤ A) (G : B ⥤ B)
    (l : a ⋙ 𝟭 E = L ⋙ b) (s : a ⋙ T = F ⋙ a) (t : b ⋙ T = G ⋙ b)
    (d : E) (e : T.obj d ≅ d)
    (u : ∀ M : a.Fiber (T.obj d), Σ M' : a.Fiber d,
      {i : M.val ≅ M'.val // a.map i.hom ≫ eqToHom M'.property = eqToHom M.property ≫ e.hom})
    (v : ∀ M : b.Fiber (T.obj d), Σ M' : b.Fiber d,
      {i : M.val ≅ M'.val // b.map i.hom ≫ eqToHom M'.property = eqToHom M.property ≫ e.hom})
    (h : transport a b L (𝟭 E) l d ⋙ transport b b G T t d =
      transport a a F T s d ⋙ transport a b L (𝟭 E) l (T.obj d))
    (k : L ⋙ G = F ⋙ L)
    (X : F ≅ 𝟭 _) (Y : G ≅ 𝟭 _) (z : T.obj d ≅ d) (same : e = z)
    (sa : ∀ M : a.Fiber d, a.map (X.hom.app M.val) ≫ eqToHom M.property =
      eqToHom ((transport a a F T s d).obj M).property ≫ z.hom)
    (sb : ∀ M : b.Fiber d, b.map (Y.hom.app M.val) ≫ eqToHom M.property =
      eqToHom ((transport b b G T t d).obj M).property ≫ z.hom)
    (native : ∀ M, (eqToIso k).hom.app M ≫ L.map (X.hom.app M) = Y.hom.app (L.obj M))
    (M : a.Fiber d) :
    (compareRefixedRoutes a b L l e u v
      (transport a b L (𝟭 E) l d ⋙ transport b b G T t d)
      (transport a a F T s d) (eqToIso h)).hom.app M ≫
        (transport a b L (𝟭 E) l d).map ((transportRefixUnit a F T s d e u X z same sa).hom.app M) =
      (transportRefixUnit b G T t d e v Y z same sb).hom.app ((transport a b L (𝟭 E) l d).obj M) :=
  mixedTransportUnit a b L T F G l s t d e u v h k
    (transportRefixUnit a F T s d e u X z same sa)
    (transportRefixUnit b G T t d e v Y z same sb) X Y
    (transportRefixUnit_readout a F T s d e u X z same sa)
    (transportRefixUnit_readout b G T t d e v Y z same sb) native M

end SHIGURE.PolynomialRealizations.FixedShared
