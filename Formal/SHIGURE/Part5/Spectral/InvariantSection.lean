import Formal.SHIGURE.Part5.Spectral.InvariantValue
import Formal.SHIGURE.Part5.Spectral.InvariantChart
import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# 定理D.8・16.32　固定値域のスカラー読み出し

## Implementation notes

大域切断を整数環上のアフィン直線への射で表す。局所自明化における値の一致を
切断の等式に戻すことで、非アフィンな試験スキームでも同じ係数変更則を得る。
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry
open CartesianMonoidalCategory
open scoped MonoidalCategory
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

variable {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S} (a : RightSchemeAction G X)
  (b : Γ(X.left, ⊤))
  (hb : a.action.left.appTop.hom b = (fst X G.X).left.appTop.hom b)

/-- 定理D.8 の値域を固定したスカラーの表示。 -/
private abbrev line : Scheme.{u} := Spec (CommRingCat.of (MvPolynomial PUnit.{u+1} (ULift.{u} ℤ)))

/-- 定理D.8 のスカラーをアフィン直線への射と同一視する。 -/
private def scalarEquiv (B : Scheme.{u}) : (B ⟶ line) ≃ Γ(B, ⊤) :=
  (AffineSpace.toSpecMvPolyIntEquiv PUnit).trans (Equiv.funUnique PUnit Γ(B, ⊤))

include hb in
/-- 定理D.8 のスカラー不変性から射の不変性を得る。 -/
private theorem scalar_invariant :
    a.action.left ≫ (scalarEquiv X.left).symm b = (fst X G.X).left ≫ (scalarEquiv X.left).symm b := by
  apply (scalarEquiv _).injective
  change a.action.left.appTop.hom (scalarEquiv _ ((scalarEquiv _).symm b)) =
    (fst X G.X).left.appTop.hom (scalarEquiv _ ((scalarEquiv _).symm b))
  rwa [Equiv.apply_symm_apply]

/-- 定理D.8 のフレーム不変なスカラーを任意の試験上に降ろした切断。 -/
def scalar (Y : All a) : Γ(Y.base, ⊤) :=
  scalarEquiv _ (reading a _ (scalar_invariant a b hb) Y)

/-- 定理D.8 の降下したスカラーの torsor への引き戻し。 -/
theorem scalar_spec (Y : All a) :
    (object a Y).torsor.total.hom.appTop.hom (scalar a b hb Y) = (object a Y).map.left.appTop.hom b := by
  have e := congrArg (scalarEquiv _) (reading_spec a _ (scalar_invariant a b hb) Y)
  change _ = (object a Y).map.left.appTop.hom (scalarEquiv _ ((scalarEquiv _).symm b)) at e
  rwa [Equiv.apply_symm_apply] at e

/-- 定理D.8 の任意の試験射でのスカラーの係数変更則。 -/
theorem scalar_map {Y Y' : All a} (f : Y ⟶ Y') :
    f.base.appTop.hom (scalar a b hb Y') = scalar a b hb Y :=
  congrArg (scalarEquiv _) (reading_natural a _ (scalar_invariant a b hb) f)

/-- 定理D.8 の標準アトラス上でのスカラー読み出しの復元。 -/
theorem scalar_atlas :
    scalar a b hb ⟨X.left, regularQuotientObject a (𝟙 X)⟩ = b :=
  (congrArg (scalarEquiv _) (reading_atlas a _ (scalar_invariant a b hb))).trans
    (Equiv.apply_symm_apply _ _)

/-- 定理D.8 の固定値域での降下条件。全試験で自然な切断を選び、
アトラスで元の値を復元し、各 torsor 上で同変射による値に戻ることと、
作用と射影への引き戻しが一致することは同値。 -/
theorem scalar_descent_iff :
    (∃ d : ∀ Y : All a, Γ(Y.base, ⊤),
      (∀ {Y Y' : All a} (f : Y ⟶ Y'), f.base.appTop.hom (d Y') = d Y) ∧
      d ⟨X.left, regularQuotientObject a (𝟙 X)⟩ = b ∧
      ∀ Y, (object a Y).torsor.total.hom.appTop.hom (d Y) = (object a Y).map.left.appTop.hom b) ↔
    a.action.left.appTop.hom b = (fst X G.X).left.appTop.hom b := by
  constructor
  · rintro ⟨d, _, e, w⟩
    let Q := regularQuotientObject a (𝟙 X)
    have hd := w ⟨X.left, Q⟩
    rw [e] at hd
    let r := (scalarEquiv X.left).symm b
    have h : Q.torsor.total.hom ≫ r = Q.map.left ≫ r := by
      apply (scalarEquiv _).injective
      change Q.torsor.total.hom.appTop.hom (scalarEquiv X.left r) =
        Q.map.left.appTop.hom (scalarEquiv X.left r)
      rw [show scalarEquiv X.left r = b from Equiv.apply_symm_apply _ _]
      exact hd
    have hi := congrArg (scalarEquiv _) (invariant_of_regular a r h)
    change a.action.left.appTop.hom (scalarEquiv X.left r) =
      (fst X G.X).left.appTop.hom (scalarEquiv X.left r) at hi
    rwa [show scalarEquiv X.left r = b from Equiv.apply_symm_apply _ _] at hi
  · intro h
    exact ⟨scalar a b h, fun f => scalar_map a b h f, scalar_atlas a b h, scalar_spec a b h⟩

end SHIGURE.Diagnostic.Tests
