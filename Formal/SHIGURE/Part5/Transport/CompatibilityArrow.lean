import Formal.SHIGURE.Part5.Transport.CompatibilityStrict
import Formal.SHIGURE.Part5.Transport.ConstraintMeaning

/-!
# 構成14.10c　変更亜群の二端点からの同定

## Implementation notes

辺そのものの等式は両端の等式と可換正方形による。変更亜群の射の成分まで比較する。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals DeclarationContext PolynomialTotalTerminals
open PolynomialIndexedNativeComparisons
namespace Compatibility
variable [Algebra k R] [Algebra k S] [Algebra k U]
/-- 変更の比較の始域と終域が標準比較なら、その全体も標準比較。 -/
theorem arrow {A : Type*} [Category A] {x y : ChangeGroupoid A}
    (i : x ⟶ y) (l : x.of.left = y.of.left) (r : x.of.right = y.of.right)
    (hl : i.iso.hom.left = eqToHom l) (hr : i.iso.hom.right = eqToHom r) :
    ∃ e : x = y, i = eqToHom e := by
  have e : x = y := by
    have a : x.of = y.of := by
      apply Arrow.ext l r
      have w := i.iso.hom.w
      rw [hl,hr,Functor.id_map,Functor.id_map] at w
      rw [← Category.assoc, w, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    exact congrArg Core.mk a
  refine ⟨e,?_⟩
  subst y
  apply Core.hom_ext
  apply Arrow.hom_ext
  · exact hl
  · exact hr

open FinitePolynomialConditional

/-- 各辺とその両端を変換する関手の比較を同定する。 -/
theorem edge (D : Input k) (e : D.shape.Edge) (b : R →ₐ[k] S) :
    ∃ h : move D b ⋙ edgeReadout (R := S) D.spec D.shape D.same D.original e =
      edgeReadout (R := R) D.spec D.shape D.same D.original e ⋙ mapChanges (totalFunctor b.toRingHom),
      edgeIso D e b = eqToIso h := by
  apply of_app
  intro x
  exact arrow _ (left_eq D e b x) (right_eq D e b x)
    (edgeIso_hom_left D e b x) (edgeIso_hom_right D e b x)


end Compatibility
end SHIGURE.Transport.Constraint
