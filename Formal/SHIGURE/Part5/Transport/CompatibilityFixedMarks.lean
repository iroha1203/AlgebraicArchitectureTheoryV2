import Formal.SHIGURE.Part5.Transport.CompatibilitySelection
import Formal.SHIGURE.Part5.Transport.CompatibilityMarks

/-!
# 構成14.10c　固定された任意の図式との同定

## Implementation notes

一段階の同定は固定図式を持つ解族の fixed_iso と同じ向きで、始点に比較を前置する。
固定先そのものが実行図式の一部であることを必要としない。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals DeclarationContext PolynomialTotalTerminals
open PolynomialIndexedNativeComparisons
namespace Compatibility
variable [Algebra k R] [Algebra k S] [Algebra k U]
open CategoryTheory.Functor
variable (D : Input k) {K : Type*} [Category K] (i : K ⥤ D.shape.Execution)
  {d : K ⥤ TotalCategory (polynomialTotalSemantics R)}
  {x : Admitted D R} (α : (Constraint.select D i R).obj x ≅ d)

/-- 係数変更で送られる固定同定は成分ごとの関手像。 -/
theorem fixed_map (b : R →ₐ[k] S) :
    HEq ((selectIso D i b).app x ≪≫ isoWhiskerRight α (totalFunctor b.toRingHom))
      (isoWhiskerRight α (totalFunctor b.toRingHom)) :=
  push _ (component (select_eq D i b) x)

/-- 恒等関手と等しい関手による同定の像。 -/
private theorem identity_image {A : Type*} [Category A] {F : A ⥤ A} (e : F = 𝟭 A)
    {X Y : K ⥤ A} (f : X ≅ Y) : HEq (isoWhiskerRight f F) f := by
  subst F
  rfl

/-- 固定同定の移送の単位。 -/
theorem fixed_map_id :
    HEq ((selectIso D i (AlgHom.id k R)).app x ≪≫
      isoWhiskerRight α (totalFunctor (AlgHom.id k R).toRingHom)) α := by
  have h := identity_image (totalFunctor_id (R := R)) α
  have g := fixed_map D i α (AlgHom.id k R)
  exact g.trans h

/-- 図式の同定の二段階の貼り合わせに、成分ごとの関手像の合成則を適用する。 -/
private theorem compose_image {A B C : Type*} [Category A] [Category B] [Category C]
    {X Y : K ⥤ A} (f : X ≅ Y) {F : A ⥤ B} {G : B ⥤ C} {H : A ⥤ C}
    (q : F ⋙ G = H) {Z : K ⥤ B} {L M : K ⥤ C}
    {u : Z ≅ X ⋙ F} {v : L ≅ Z ⋙ G} {w : M ≅ X ⋙ H}
    (a : ∃ p : Z = X ⋙ F, u = eqToIso p) (b : ∃ p : L = Z ⋙ G, v = eqToIso p)
    (c : ∃ p : M = X ⋙ H, w = eqToIso p) :
    HEq (v ≪≫ isoWhiskerRight (u ≪≫ isoWhiskerRight f F) G) (w ≪≫ isoWhiskerRight f H) := by
  have z : (whiskeringRight K _ _).obj F ⋙ (whiskeringRight K _ _).obj G =
      (whiskeringRight K _ _).obj H := congrArg (whiskeringRight K _ _).obj q
  exact push_comp f z a b c

/-- 固定先と同定の両方が合成係数射でも同じ像を持つ。 -/
theorem fixed_map_comp (b : R →ₐ[k] S) (c : S →ₐ[k] U) :
    HEq ((selectIso D i c).app ((reading D b).admitted.obj x) ≪≫
      isoWhiskerRight ((selectIso D i b).app x ≪≫ isoWhiskerRight α (totalFunctor b.toRingHom))
        (totalFunctor c.toRingHom))
      ((selectIso D i (c.comp b)).app x ≪≫ isoWhiskerRight α (totalFunctor (c.comp b).toRingHom)) :=
  compose_image α (totalFunctor_comp b.toRingHom c.toRingHom)
    (component (select_eq D i b) x)
    (component (select_eq D i c) ((reading D b).admitted.obj x))
    (component (select_eq D i (c.comp b)) x)


end Compatibility
end SHIGURE.Transport.Constraint
