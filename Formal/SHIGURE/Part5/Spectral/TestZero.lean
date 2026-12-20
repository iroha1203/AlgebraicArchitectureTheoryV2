import Formal.SHIGURE.Part5.Spectral.TestAbove
import Formal.SHIGURE.Part5.Spectral.SpectrumGeneral
import Formal.SHIGURE.Part5.Spectral.TestExample

/-!
# 定理D.8・16.32　零の読み出しと空の支持

## Implementation notes

同じ試験対象に対し、零の一階自己準同型から得る変数多項式と空積を比較する。
試験対象のスキームに点があれば前者で切断を構成でき、後者の根スキームには点がない。
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

open Polynomial SHIGURE.FiniteRoot CommRingCat

/-- 定理D.8 の試験圏で、零の読み出しに対応する変数多項式の零切断。 -/
def zeroSection (B : Scheme.{u}) : B ⟶ RootFamily.scheme B.toSpecΓ X :=
  (RootFamily.square B.toSpecΓ X).lift
    (B.toSpecΓ ≫ Spec.map (ofHom (AdjoinRoot.lift (f := X) (RingHom.id Γ(B, ⊤)) 0 (by simp))))
    (𝟙 B) (by
      rw [Category.assoc, projection, ← Spec.map_comp, ← ofHom_comp, AdjoinRoot.lift_comp_of,
        ofHom_id, Spec.map_id, Category.comp_id, Category.id_comp])

/-- 定理D.8 の試験で零切断は根スキームの射影の右逆になる。 -/
theorem zeroSection_display (B : Scheme.{u}) :
    zeroSection B ≫ RootFamily.display B.toSpecΓ X = 𝟙 B := by
  unfold zeroSection
  exact (RootFamily.square B.toSpecΓ X).lift_snd _ _ _

/-- 定理D.8 の同じ恒等点で零の読み出しと空の支持を検査する。 -/
theorem roots_test (B : Scheme.{u}) (b : B) :
    let Y := identityTest B
    Nonempty ((roots (fun _ => X) (by intros; simp)).obj Y).carrier ∧
      ¬ Nonempty ((roots (fun _ => 1) (by intros; simp)).obj Y).carrier := by
  intro Y
  exact ⟨⟨zeroSection B b⟩, fun ⟨x⟩ => (Spectral.empty_scheme_one B).false x⟩

end SHIGURE.Diagnostic.Tests
