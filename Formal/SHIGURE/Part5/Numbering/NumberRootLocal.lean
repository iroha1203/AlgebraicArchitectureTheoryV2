import Formal.SHIGURE.Part5.Numbering.NumberLocal
import Formal.SHIGURE.Part5.Numbering.NumberNil
import Formal.SHIGURE.Part5.Geometry.EtaleRootChange

/-!
# 命題D.9・定理16.32　有限根の順像と置換加群の定数層

## Implementation notes

任意のスキーム上の有限根の表示に補題D.6 の標準比較を適用し、その後で冪零部分への制限を行う。
逆像での比較を先に行うことで、有限 étale 部分自体を多項式の根スキームで表示する必要がない。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {U R T : Scheme.{u}} (q : R ⟶ U) (n : ℕ)
  [IsFinite q] [Etale q] {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ U)
  (e : Fin n ≃ Fiber x q) [ConnectedSpace U]

local notation "w₀" => based q n x e
local notation "p₀" => componentMap x (forget q n) w₀
open SHIGURE.SmallEtale Opposite
variable [IsAlgClosed Ω] (Λ : Type u) [Ring Λ]
attribute [local instance] hasSheafifyModule
open SHIGURE.FiniteRoot
variable {Z : Scheme.{u}} (p : Z ⟶ U) (i : R ⟶ Z) (hi : i ≫ p = q)
  [IsClosedImmersion i] (hn : IsNilpotent i.ker)
  {A : Type u} [CommRing A] {P : Polynomial A}
  {j : Z ⟶ Spec (.of (AdjoinRoot P))} {t : U ⟶ Spec (.of A)}
  (hP : P.Monic) (h : IsPullback j p (FiniteRoot.projection P) t)

/-- 命題D.9 で根スキーム自体が有限 étale の場合の閉埋め込みは恒等射でよい。 -/
theorem nilpotent_identity (Z : Scheme.{u}) : IsNilpotent (Scheme.Hom.ker (𝟙 Z)) := by
  rw [Scheme.Hom.ker_eq_bot_of_isIso, ← Scheme.IdealSheafData.zero_eq_bot]
  refine ⟨1, Scheme.IdealSheafData.ext ?_⟩
  rw [Scheme.IdealSheafData.ideal_pow, pow_one]

/-- 命題D.9 の冪零閉埋め込みによる制限を、任意の基底変更後に適用した同型。 -/
def restrictIso (i : R ⟶ Z) (hi : i ≫ p = q) [IsClosedImmersion i]
    (hn : IsNilpotent i.ker) (g : T ⟶ U) :
    direct (pullback.fst g p) Λ ≅ direct (pullback.fst g q) Λ := by
  let hp := (IsPullback.of_hasPullback g p).flip
  let hq := (IsPullback.of_hasPullback g q).flip
  letI := surjective_of_isNilpotent_ker i hn
  have hh := isPullback_restrictionPullback hp hq i hi
  letI : Surjective (restrictionPullback hp hq i hi) :=
    MorphismProperty.of_isPullback hh inferInstance
  letI : IsClosedImmersion (restrictionPullback hp hq i hi) :=
    MorphismProperty.of_isPullback hh inferInstance
  letI := isIso_restriction _ _ Λ _ (restrictionPullback_snd hp hq i hi)
  exact asIso (restriction _ _ Λ _ (restrictionPullback_snd hp hq i hi))

omit [IsFinite q] [Etale q] [ConnectedSpace U] in
/-- 命題D.9 の基底変更後の制限同型の順射は標準の部分族制限。 -/
theorem restrictIso_hom (g : T ⟶ U) :
    let hp := (IsPullback.of_hasPullback g p).flip
    let hq := (IsPullback.of_hasPullback g q).flip
    (restrictIso q Λ p i hi hn g).hom =
      restriction _ _ Λ _ (restrictionPullback_snd hp hq i hi) := rfl

/-- 命題D.9・定理16.32 の番号付けの連結な有限 étale 全射上での局所自明化。
本文の根スキームは補題D.6 のモニック多項式の引き戻しとして与える。 -/
def rootLocalIso :
    ((change p₀).sheafPullback (ModuleCat.{u+1} Λ)
      U.smallEtaleTopology (component x (forget q n) w₀).toScheme.smallEtaleTopology).obj (direct p Λ) ≅
      (constantSheaf (component x (forget q n) w₀).toScheme.smallEtaleTopology (ModuleCat.{u+1} Λ)).obj
        (ModuleCat.of Λ (ULift.{u+1} (Fiber x q → Λ))) :=
  rootChange h (IsPullback.of_hasPullback p₀ p).flip hP Λ ≪≫
    restrictIso q Λ p i hi hn p₀ ≪≫ splitConstantIso q n x e Λ

/-- 命題D.9 で根スキーム自身が有限 étale なら同じ比較を恒等閉埋め込みで得る。 -/
def etaleLocalIso {j : R ⟶ Spec (.of (AdjoinRoot P))} (hr : IsPullback j q (FiniteRoot.projection P) t) :
    ((change p₀).sheafPullback (ModuleCat.{u+1} Λ)
      U.smallEtaleTopology (component x (forget q n) w₀).toScheme.smallEtaleTopology).obj (direct q Λ) ≅
      (constantSheaf (component x (forget q n) w₀).toScheme.smallEtaleTopology (ModuleCat.{u+1} Λ)).obj
        (ModuleCat.of Λ (ULift.{u+1} (Fiber x q → Λ))) :=
  rootLocalIso q n x e Λ q (𝟙 R) (Category.id_comp q) (nilpotent_identity R) hP hr

end SHIGURE.Diagnostic.Numbering
