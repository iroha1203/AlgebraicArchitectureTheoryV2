import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.CategoryTheory.Sites.Point.Over
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
# 補題D.1　小 étale site 上の幾何点

## Implementation notes

近傍を小 étale site の対象と指定した持ち上げの組として扱う。有限極限の保存にはスライス圏での表現可能関手を使う。近傍を小さい骨格に置き換えずに余極限を取るため、持ち上げの集合を対象と同じ宇宙まで上げる。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
noncomputable section
universe u
namespace SHIGURE.SmallEtale
variable {B : Scheme.{u}} {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ B)

/-- 補題D.1 の持ち上げの関手。基底への射を固定してスライス圏で取る。 -/
def lifts : B.Etale ⥤ Type (u+1) :=
  MorphismProperty.Over.forget @Etale ⊤ B ⋙
    coyoneda.obj (op (Over.mk x)) ⋙ uliftFunctor.{u+1}

/-- 補題D.1 の幾何点を通る近傍は共通の細分と平行射の等化を持つ。 -/
theorem cofiltered : IsCofiltered (lifts x).Elements := by
  letI : HasFiniteLimits (MorphismProperty.Over @Etale ⊤ B) := hasFiniteLimits_of_hasTerminal_and_pullbacks
  exact Functor.isCofiltered_elements (MorphismProperty.Over.forget @Etale ⊤ B ⋙
    coyoneda.obj (op (Over.mk x)) ⋙ uliftFunctor.{u+1})

/-- 補題D.1 の幾何点を smallEtaleTopology の点として実現する。
体の分離閉性は被覆に対する持ち上げに用いる。 -/
def point [IsSepClosed Ω] : GrothendieckTopology.Point.{u+1} B.smallEtaleTopology where
  fiber := lifts x
  isCofiltered := cofiltered x
  initiallySmall := initiallySmall_of_essentiallySmall _
  jointly_surjective {X} R hR y := by
    let F := MorphismProperty.Over.forget @Etale ⊤ B
    let Φ := (Scheme.geometricFiber Ω).over (X := B) x
    have H : CoverPreserving B.smallEtaleTopology (Scheme.etaleTopology.over B) F :=
      Functor.inducedTopology_coverPreserving (MorphismProperty.Over.forget @Etale ⊤ B)
        (Scheme.overGrothendieckTopology @Etale B)
    obtain ⟨Y, f, ⟨Z, g, k, hg, rfl⟩, ⟨z,hz⟩, he⟩ :=
      Φ.jointly_surjective (Sieve.functorPushforward F R) (H.1 hR)
        ⟨y.down.left,Over.w y.down⟩
    have hz' : z ≫ Y.hom = x := hz
    have he' : z ≫ (k ≫ F.map g).left = y.down.left := congrArg Subtype.val he
    refine ⟨Z, g, hg, ⟨Over.homMk z hz' ≫ k⟩, ?_⟩
    apply ULift.ext
    apply Over.OverMorphism.ext
    exact (Category.assoc _ _ _).trans he'

end SHIGURE.SmallEtale
