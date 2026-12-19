import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialCarrier
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialChangeComparisons
import Mathlib.CategoryTheory.Widesubcategory

/-!
# 構成14.10b　線形な状態写像と比較

## Implementation notes

第7章の加群層の射を実際の操作へ埋め込む。全テストによる検出を使い、
合成や比較の等号が元の線形写像の等号と同値であることを確かめる。
-/

open AlgebraicGeometry CategoryTheory
open SHIGURE.PolynomialRealizations SHIGURE.SchemeDescent
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Poly
variable {X Y Z : Scheme.{u}}

namespace Carrier
variable {A B : Carrier X}

/-- 準連接な始域を使い、線形写像を全テストから復元する。 -/
theorem linear_injective : Function.Injective (linear (A := A) (B := B)) := by
  intro h k e
  apply moduleMap_eq_of_all_test_points A.finite.quasiCoherent
  intro T p x
  exact congrArg (fun a => (points p).map a x) e

/-- 全テストに同一の加群層の射を施す条件。 -/
def linearMaps (X : Scheme.{u}) : MorphismProperty (Carrier X) :=
  fun A B p => ∃ h : A.obj ⟶ B.obj, linear (A := A) (B := B) h = p

/-- 恒等と合成で閉じる。 -/
instance multiplicative : (linearMaps X).IsMultiplicative where
  id_mem A := ⟨𝟙 _,SheafNaturalMap.ofModuleHom_id _⟩
  comp_mem _ _ hf hg := by
    obtain ⟨h,rfl⟩ := hf
    obtain ⟨k,rfl⟩ := hg
    exact ⟨h ≫ k,SheafNaturalMap.ofModuleHom_comp _ _⟩

/-- 線形な状態射・比較は係数変更後にも線形。 -/
theorem pull_linear (f : Y ⟶ X) {p : A ⟶ B} (h : linearMaps X p) :
    linearMaps Y ((pull f).map p) := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨(Scheme.Modules.pullback f).map k,(linear_pull f k).symm⟩

/-- 状態射と条件付きの操作の間の全単射。 -/
def homEquiv : (A.obj ⟶ B.obj) ≃ {p : A ⟶ B // linearMaps X p} :=
  Equiv.ofBijective (fun h => ⟨linear h,h,rfl⟩)
    ⟨fun _ _ e => linear_injective (congrArg Subtype.val e),fun p => by
      obtain ⟨k,hk⟩ := p.property
      exact ⟨k,Subtype.ext hk⟩⟩

end Carrier

end SHIGURE.Transport.Execution.Marked.Poly
