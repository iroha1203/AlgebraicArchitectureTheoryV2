import Formal.SHIGURE.Part5.Geometry.ScalarCocycle

/-!
# 構成16.8・D.7　三重の重なりにおける正則読み出しの一致

## Implementation notes

チャートの族を任意の添字で抽出し、それらを経由する一つの射を取る。
三つのチャートのファイバー積ではこの射は三つの射影から得られる。
各チャートにわたる一致は大域読み出しの制限式から復元する。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat Polynomial Opposite
open SHIGURE.FiniteRoot SHIGURE.SmallEtale
noncomputable section
universe u v
namespace SHIGURE.Diagnostic.Scalar

open RootFamily
attribute [local instance] hasSheafifyModule
variable {T : Scheme.{u}} {L S : Type u} {R : CommRingCat.{u}} (g : T ⟶ Spec R)

/-- 付録D.2 の各アフィンチャートへの制限等式は、さらに任意の射で引き戻しても保たれる。
`ha` は `existsUnique_glue_affine_diagnostics` の大域読み出しについての等式。 -/
theorem overlapMap_of_global {B : Scheme.{u}} (i : Spec R ⟶ B)
    (a : L → S → Γ(B, ⊤)) (f : L → S → R)
    (ha : ∀ l s, i.appTop (a l s) = (Scheme.ΓSpecIso R).inv (f l s)) (l : L) (s : S) :
    overlapMap g (f l s) = (g ≫ i).appTop (a l s) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, CommRingCat.comp_apply, ha]

/-- 付録D.2 の重なりでの共通係数。任意のチャート族が一つの基底射を経由するとき、
三重の比較にも使える `compareSystems` と `compareComplexes` の一致条件を得る。 -/
theorem common_readings {B : Scheme.{u}} (𝒰 : Scheme.AffineOpenCover.{v} B)
    (f : ∀ i, L → S → 𝒰.X i)
    (agree : ∀ i j l s,
      (pullback.fst (𝒰.f i) (𝒰.f j)).appTop ((Scheme.ΓSpecIso (𝒰.X i)).inv (f i l s)) =
      (pullback.snd (𝒰.f i) (𝒰.f j)).appTop ((Scheme.ΓSpecIso (𝒰.X j)).inv (f j l s)))
    {I : Type*} (j : I → 𝒰.I₀) (p : T ⟶ B) (q : ∀ i, T ⟶ Spec (𝒰.X (j i)))
    (hp : ∀ i, q i ≫ 𝒰.f (j i) = p) :
    ∃ c : L → S → Γ(T, ⊤), ∀ i l s, overlapMap (q i) (f (j i) l s) = c l s := by
  obtain ⟨a, ha, _⟩ := existsUnique_glue_affine_readings 𝒰 f agree
  refine ⟨fun l s => p.appTop (a l s), fun i l s => ?_⟩
  rw [overlapMap_of_global (q i) _ a _ (ha (j i)), hp]

end SHIGURE.Diagnostic.Scalar
