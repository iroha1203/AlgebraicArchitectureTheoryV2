import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContextLaws
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedMixedTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedMixedPasting

/-! # Preservation of the coefficient tower under passage to fixed data

## Implementation notes

Theorem 7.6 only needs the squares of the six inclusions supplied by
Construction 7.4 and the three supported restriction comparisons of
Construction 7.5. Naturality is applied to the second inclusion, at the
actual first comparison in the fiber. Neither refix is assumed trivial.
-/

namespace SHIGURE.PolynomialRealizations.FixedShared
open CategoryTheory SemanticChanges NativeFixedReduct
open CategoryTheory.Functor.Fiber

/-- Theorem 7.6. The tower equation descends from the total categories
when the supplied comparisons read back to the original comparisons. -/
theorem mixedTransportTower {A B C D E H X Y Z : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D] [Category* E] [Category* H]
    [Category* X] [Category* Y] [Category* Z]
    (a : A ⥤ X) (b : B ⥤ X) (c : C ⥤ Y) (d : D ⥤ Y) (e : E ⥤ Z) (h : H ⥤ Z)
    (P : A ⥤ B) (Q : C ⥤ D) (R : E ⥤ H)
    (p : a ⋙ 𝟭 X = P ⋙ b) (q : c ⋙ 𝟭 Y = Q ⋙ d) (r : e ⋙ 𝟭 Z = R ⋙ h)
    (x : X) (y : Y) (z : Z)
    (F : A ⥤ C) (G : C ⥤ E) (K : A ⥤ E)
    (F' : B ⥤ D) (G' : D ⥤ H) (K' : B ⥤ H)
    (α : P ⋙ F' ≅ F ⋙ Q) (β : Q ⋙ G' ≅ G ⋙ R) (γ : P ⋙ K' ≅ K ⋙ R)
    (u : F ⋙ G ≅ K) (v : F' ⋙ G' ≅ K')
    (f : a.Fiber x ⥤ c.Fiber y) (g : c.Fiber y ⥤ e.Fiber z) (k : a.Fiber x ⥤ e.Fiber z)
    (f' : b.Fiber x ⥤ d.Fiber y) (g' : d.Fiber y ⥤ h.Fiber z) (k' : b.Fiber x ⥤ h.Fiber z)
    (iF : fiberInclusion ⋙ F ≅ f ⋙ fiberInclusion)
    (iG : fiberInclusion ⋙ G ≅ g ⋙ fiberInclusion)
    (iK : fiberInclusion ⋙ K ≅ k ⋙ fiberInclusion)
    (jF : fiberInclusion ⋙ F' ≅ f' ⋙ fiberInclusion)
    (jG : fiberInclusion ⋙ G' ≅ g' ⋙ fiberInclusion)
    (jK : fiberInclusion ⋙ K' ≅ k' ⋙ fiberInclusion)
    (α' : transport a b P (𝟭 X) p x ⋙ f' ≅ f ⋙ transport c d Q (𝟭 Y) q y)
    (β' : transport c d Q (𝟭 Y) q y ⋙ g' ≅ g ⋙ transport e h R (𝟭 Z) r z)
    (γ' : transport a b P (𝟭 X) p x ⋙ k' ≅ k ⋙ transport e h R (𝟭 Z) r z)
    (u' : f ⋙ g ≅ k) (v' : f' ⋙ g' ≅ k')
    (first : ContextInclusionLaw a b c d P Q p q x y F F' α f f' iF jF α')
    (second : ContextInclusionLaw c d e h Q R q r y z G G' β g g' iG jG β')
    (direct : ContextInclusionLaw a b e h P R p r x z K K' γ k k' iK jK γ')
    (lower : ContextTowerLaw fiberInclusion fiberInclusion fiberInclusion
      (F := f) (G := g) (K := k) (F' := F) (G' := G) (K' := K) iF iG iK u' u)
    (upper : ContextTowerLaw fiberInclusion fiberInclusion fiberInclusion
      (F := f') (G := g') (K := k') (F' := F') (G' := G') (K' := K') jF jG jK v' v)
    (native : ContextTowerLaw P Q R α β γ u v) :
    ContextTowerLaw (transport a b P (𝟭 X) p x) (transport c d Q (𝟭 Y) q y)
      (transport e h R (𝟭 Z) r z) α' β' γ' u' v' := by
  intro M
  let N := (transport a b P (𝟭 X) p x).obj M
  let Mf := f.obj M
  let Nf := f'.obj N
  let w := α'.hom.app M
  apply Subtype.ext
  exact refixedContextTower Q R G' G β.hom
    (A := F'.obj N.val) (B := Nf.val) (X := F.obj M.val) (Y := Mf.val)
    (jF.app N) (iF.hom.app M) (jG.app Nf) (iG.hom.app Mf)
    (jG.hom.app ((transport c d Q (𝟭 Y) q y).obj Mf))
    (jK.hom.app N) (iK.hom.app M) w.val (β'.hom.app Mf).val (γ'.hom.app M).val
    (g'.map w).val (v'.hom.app N).val (u'.hom.app M).val
    ((Category.assoc _ _ _).trans (upper N).symm)
    ((Category.assoc _ _ _).trans (lower M).symm) (first M) (second Mf) (direct M)
    (jG.hom.naturality w) (native M.val)

end SHIGURE.PolynomialRealizations.FixedShared
