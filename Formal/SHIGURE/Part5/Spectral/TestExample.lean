import Formal.SHIGURE.Part5.Spectral.TestCoverage
import Formal.SHIGURE.Part5.Geometry.EtalePointTest

/-!
# 定理D.8・16.32　恒等近傍と空の族

## Implementation notes

同じ非空の試験スキーム上で、恒等射を取る一元の族と空の族を比較する。
第6章の表現可能な擬関手でも射の定義に基底とファイバーの両方が含まれるため、
標準射をそのまま被覆に使えるかを調べる。
-/

open CategoryTheory CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

variable {G : SchemePF.{u}} {P : ObjectProperty (CoGrothendieck G)}
  (stable : ∀ (Y : P.FullSubcategory) (U : Y.obj.base.Etale),
    P (CoGrothendieck.domainCartesianLift Y.obj.fiber (overBase U).hom))
  (Y : P.FullSubcategory) (U : Y.obj.base.Etale)

/-- 定理D.8 の試験対象の例。第6章の表現可能な擬関手の恒等点を取る。 -/
def identityTest (B : Scheme.{u}) :
    (⊤ : ObjectProperty (CoGrothendieck (representedScheme B))).FullSubcategory :=
  ⟨⟨B, ⟨⟨𝟙 B⟩⟩⟩, trivial⟩

/-- 定理D.8 の試験対象で、恒等近傍の標準射は全点を覆う。 -/
theorem whole_family :
    family stable Y (fun _ : PUnit.{u+1} => whole Y.obj.base) ∈ (coverage stable) Y :=
  family_mem stable Y _ fun x => ⟨PUnit.unit, x, rfl⟩

/-- 定理D.8 の空の族は、点のある試験スキームでは被覆にならない。 -/
theorem empty_not_cover (x : Y.obj.base) : (⊥ : Presieve Y) ∉ (coverage stable) Y := by
  rintro ⟨I, D, h, e⟩
  obtain ⟨i, _⟩ := h x
  have z : (⊥ : Presieve Y) (arrow stable Y (D i)) := e.symm ▸
    (show family stable Y D (arrow stable Y (D i)) from .mk i)
  exact z

/-- 定理D.8 の第6章の恒等点における二つの被覆判定と生成位相への接続。 -/
theorem coverage_test (B : Scheme.{u}) (x : B) :
    let X := identityTest B
    let h := fun (_ : (⊤ : ObjectProperty (CoGrothendieck (representedScheme B))).FullSubcategory)
        _ => True.intro
    let R := family h X (fun _ : PUnit.{u+1} => whole X.obj.base)
    R ∈ (coverage h) X ∧ (⊥ : Presieve X) ∉ (coverage h) X ∧ Sieve.generate R ∈ topology h X := by
  intro X h R
  exact ⟨whole_family h X, empty_not_cover h X x,
    (coverage h).mem_toGrothendieck_sieves_of_superset (Sieve.le_generate R) (whole_family h X)⟩

end SHIGURE.Diagnostic.Tests
