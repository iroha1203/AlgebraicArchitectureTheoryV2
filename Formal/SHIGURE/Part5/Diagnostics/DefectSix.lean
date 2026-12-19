import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# 定理16.3　相殺写像と六項列

## Implementation notes

一次コホモロジーに適用するため、異なる宇宙の加群の間の線形写像を扱う。核は部分加群、余核は像による商とする。
-/

open Module
noncomputable section
namespace SHIGURE.Diagnostic.Defect

variable {K A B C : Type*} [Field K] [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
  (f : A →ₗ[K] B) (g : B →ₗ[K] C)

/-- 定理16.3 の余核。 -/
abbrev Coker := B ⧸ LinearMap.range f

/-- 定理16.3 の先頭の包含。 -/
def includeKer : f.ker →ₗ[K] (g.comp f).ker :=
  Submodule.inclusion (by
    intro a ha
    rw [LinearMap.mem_ker] at ha ⊢
    rw [LinearMap.comp_apply, ha, map_zero])

/-- 定理16.3 の合成の核から後段の核への制限。 -/
def restrictKer : (g.comp f).ker →ₗ[K] g.ker :=
  (f.comp (g.comp f).ker.subtype).codRestrict g.ker fun x => x.property

/-- 定理16.3 の相殺写像。 -/
def cancel : g.ker →ₗ[K] Coker f := f.range.mkQ.comp g.ker.subtype

/-- 定理16.3 の後段の写像から誘導される余核間の写像。 -/
def push : Coker f →ₗ[K] Coker (g.comp f) :=
  f.range.mapQ (g.comp f).range g (by
    rintro _ ⟨x,rfl⟩
    exact ⟨x,rfl⟩)

/-- 定理16.3 の最後の射影。 -/
def project : Coker (g.comp f) →ₗ[K] Coker g :=
  (g.comp f).range.mapQ g.range LinearMap.id (by
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,rfl⟩)

/-- 定理16.3 の包含の座標式。 -/
theorem includeKer_val (x : f.ker) : (includeKer f g x).val = x.val := rfl

/-- 定理16.3 の制限の座標式。 -/
theorem restrictKer_val (x : (g.comp f).ker) : (restrictKer f g x).val = f x.val := rfl

/-- 定理16.3 の相殺写像は後段の核の元の剰余類を取る。 -/
theorem cancel_apply (x : g.ker) : cancel f g x = f.range.mkQ x.val := rfl

/-- 定理16.3 の後段による余核の像の式。 -/
theorem push_apply (y : B) :
    push f g (f.range.mkQ y) = (g.comp f).range.mkQ (g y) := rfl

/-- 定理16.3 の最後の射影は代表元を保つ。 -/
theorem project_apply (z : C) :
    project f g ((g.comp f).range.mkQ z) = g.range.mkQ z := rfl

/-- 定理16.3 の欠損の次元対。有限次元性は次元等式で使う。 -/
def defect : ℕ × ℕ := (finrank K f.ker, finrank K (Coker f))

/-- 定理16.3 の相殺の階数。 -/
def rank : ℕ := finrank K (cancel f g).range

end SHIGURE.Diagnostic.Defect
