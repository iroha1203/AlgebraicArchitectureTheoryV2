import Formal.SHIGURE.Part5.Geometry.EtaleAffine
import Formal.SHIGURE.Part5.Geometry.EtalePointTest

/-!
# 付録D.1　同じ幾何点を通るアフィン近傍と非アフィン近傍

## Implementation notes

小 étale site の近傍を比較するため、可算無限個の一点スキームの直和を取る。
有限直和では全体もアフィンになる。第 0 成分の包含を幾何点に選ぶと、
その成分から全体への細分の射も同じ包含で与えられる。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section
namespace SHIGURE.SmallEtale

local notation "Ω" => AlgebraicClosure ℚ
local notation "X" => (fun _ : ℕ => Spec (CommRingCat.of Ω))
local notation "x₀" => Sigma.ι X 0

/-- 付録D.1 の非アフィン近傍の例に使う補題。各成分に体の閉点があるため、
成分番号を取る連続写像は無限離散空間への全射となる。 -/
private theorem not_compact_countable_spec : ¬ CompactSpace ↥(∐ X) := by
  intro h
  let p : (∐ X :) → ℕ := Sigma.fst ∘ (sigmaMk X).symm
  have hp : Continuous p :=
    (continuous_def.mpr fun s _ => isOpen_sigma_fst_preimage s).comp (sigmaMk X).symm.continuous
  have hs : Function.Surjective p := by
    intro n
    exact ⟨sigmaMk X ⟨n, IsLocalRing.closedPoint Ω⟩,
      congrArg Sigma.fst ((sigmaMk X).symm_apply_apply _)⟩
  have hf := (isCompact_range hp).finite_of_discrete
  rw [Set.range_eq_univ.mpr hs] at hf
  exact Set.infinite_univ hf

/-- 付録D.1 の `affineNeighborhood` の否定例。代数閉体には有理数体の代数閉包を取り、
恒等近傍の非アフィン性を `not_compact_countable_spec` から得る。 -/
theorem not_affineNeighborhood_whole_sigma :
    ¬ affineNeighborhood x₀ ⟨whole (∐ X), wholeLift x₀⟩ := by
  intro h
  change IsAffine (∐ X) at h
  exact not_compact_countable_spec (Scheme.compactSpace_of_isAffine _)

/-- 付録D.1 の `affineNeighborhood` の肯定例。上と同じ代数閉体の第 0 成分は
開埋め込みにより étale で、恒等射による持ち上げは全体への細分で保たれる。 -/
theorem affineNeighborhood_sigma_component :
    let U : (∐ X).Etale := MorphismProperty.Over.mk ⊤ x₀ (inferInstanceAs (Etale x₀))
    let V : (lifts x₀).Elements := ⟨U, liftTo x₀ U (𝟙 _) (Category.id_comp x₀)⟩
    affineNeighborhood x₀ V ∧ Nonempty (V ⟶ ⟨whole (∐ X), wholeLift x₀⟩) := by
  intro U V
  refine ⟨inferInstanceAs (IsAffine (X 0)), ?_⟩
  let f : U ⟶ whole (∐ X) := MorphismProperty.Over.homMk x₀ (Category.comp_id x₀)
  refine ⟨⟨f, ?_⟩⟩
  apply ULift.ext
  apply Over.OverMorphism.ext
  exact Category.id_comp x₀

end SHIGURE.SmallEtale
