import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedMixedTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedMixedPasting

/-! # The mixed unit in strict fibers -/

namespace SHIGURE.PolynomialRealizations.FixedShared

open CategoryTheory SemanticChanges NativeFixedReduct

/-- Theorem 7.6. Restricting the units of Setting 7.1 before or after
the refix gives the same comparison by the two inclusion squares. -/
theorem mixedTransportUnit {A B E : Type*} [Category* A] [Category* B] [Category* E]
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
    (x : transport a a F T s d ⋙ conjugateFiberMaps a e u ≅ 𝟭 _)
    (y : transport b b G T t d ⋙ conjugateFiberMaps b e v ≅ 𝟭 _)
    (X : F ≅ 𝟭 _) (Y : G ≅ 𝟭 _)
    (left : ∀ M, (Functor.isoWhiskerLeft (transport a a F T s d)
      (conjugateFiberInclusion a e u)).hom.app M ≫ (x.hom.app M).val = X.hom.app M.val)
    (right : ∀ M, (Functor.isoWhiskerLeft (transport b b G T t d)
      (conjugateFiberInclusion b e v)).hom.app M ≫ (y.hom.app M).val = Y.hom.app M.val)
    (native : ∀ M, (eqToIso k).hom.app M ≫ L.map (X.hom.app M) = Y.hom.app (L.obj M))
    (M : a.Fiber d) :
    (compareRefixedRoutes a b L l e u v
      (transport a b L (𝟭 E) l d ⋙ transport b b G T t d)
      (transport a a F T s d) (eqToIso h)).hom.app M ≫
        (transport a b L (𝟭 E) l d).map (x.hom.app M) =
      y.hom.app ((transport a b L (𝟭 E) l d).obj M) := by
  let N := (transport a b L (𝟭 E) l d).obj M
  let r := Functor.isoWhiskerLeft (transport b b G T t d) (conjugateFiberInclusion b e v)
  let z := Functor.isoWhiskerLeft (transport a a F T s d) (conjugateFiberInclusion a e u)
  let c := compareRefixedRoutes a b L l e u v
    (transport a b L (𝟭 E) l d ⋙ transport b b G T t d)
    (transport a a F T s d) (eqToIso h)
  apply Subtype.ext
  exact refixedContextUnit L (r.app N) (z.hom.app M) (c.hom.app M).val
    (x.hom.app M).val (y.hom.app N).val
    (mixedTransport a b a b L L T F G l l s t d e u v h k M)
    (left M) (right N) (native M.val)

end SHIGURE.PolynomialRealizations.FixedShared
