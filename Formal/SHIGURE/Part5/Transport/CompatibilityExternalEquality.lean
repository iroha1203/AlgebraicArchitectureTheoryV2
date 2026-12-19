import Formal.SHIGURE.Part5.Transport.CompatibilityExternalSquare

/-!
# 構成14.10c　固定部分の標準比較と同定の一致

## Implementation notes

比較が対象の等式から来ることを示してから、二つの経路の同定を比較する。
輸送後の始域と終域はそれぞれ異なる表示を持つので、等式に沿う書き換えを
HEq で表す。比較を挿入した同型の等式は `restrictIso_change` に残す。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals DeclarationContext PolynomialTotalTerminals
open Restriction PolynomialIndexedNativeComparisons
namespace Compatibility.External
variable [Algebra k R] [Algebra k S]
variable {D : Input k} (C : Plan D)

/-- 固定同定の一致のための補題。両縦辺が標準比較なら横の同型は表示を除いて等しい。 -/
theorem heq_of_square {A : Type*} [Category A] {X X' Y Y' : A}
    {a : X ≅ Y} {b : X' ≅ Y'} {s : X ≅ X'} {t : Y ≅ Y'}
    (hs : ∃ h : X = X', s = eqToIso h) (ht : ∃ h : Y = Y', t = eqToIso h)
    (h : a ≪≫ t = s ≪≫ b) : HEq a b := by
  obtain ⟨rfl,rfl⟩ := hs
  obtain ⟨rfl,rfl⟩ := ht
  apply heq_of_eq
  simpa using h

variable {K : Type*} [Category K] (i : K ⥤ D.shape.Execution)
variable {x y : Native D R} (φ : x.1 ⟶ y.1)
  (α : i ⋙ diagram D x ≅ i ⋙ diagram D y)
  (base : ∀ j, (α.hom.app j).base = D.original.theory.map φ (i.obj j).as)
variable (b : R →ₐ[k] S)

/-- 固定部分の縦辺は、各頂点での第8章の対象等式に由来する標準比較。 -/
theorem mixed_eq (x : Native D R) :
    ∃ h : i ⋙ diagram (smaller C) ((narrow C S).obj ((move D b).obj x)) =
          i ⋙ diagram (smaller C) ((move (smaller C) b).obj ((narrow C R).obj x)),
      mixed C i b x = eqToIso h :=
  ⟨congrArg (fun z : Native (smaller C) S => i ⋙ diagram (smaller C) z)
    (indexedContextCoefficient_object D.spec
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) b x), rfl⟩

/-- 設定14.9(4)。係数変更と宣言制限の順序によらず、固定部分の同定全体が一致する。 -/
theorem restrictIso_change_heq :
    HEq (restrictIso C i (x := (move D b).obj x) (y := (move D b).obj y) φ
      (changeIso i α b) (changeIso_base i φ α base b))
      (changeIso (D := smaller C) i (restrictIso C i φ α base) b) :=
  heq_of_square (mixed_eq C i b x) (mixed_eq C i b y) (restrictIso_change C i φ α base b)

end Compatibility.External
end SHIGURE.Transport.Constraint
