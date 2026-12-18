import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTheoryFamily
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafTranslation
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafTest

/-!
# 定理14.2　係数付き多項式項の Law と残差

## Implementation notes

第6章の係数付きの項を全テストで比較する。残差は出力加群の大域切断で
比較し、基底を選ばずに環の射に関する半線形性を使う。
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
namespace SHIGURE.Transport
open PolynomialRealizations RealizationFamilies
open PolynomialRealizations.LocallyFreePolynomialModels

variable {X Y W : Scheme.{u}} {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  (i : Interpretation S T) (f : Y ⟶ X) (q : W ⟶ Y) (A : LocallyFreePolynomialModels X T)

section Arithmetic

variable {k : Type u} [CommRing k] (c : k →+* Γ(X, ⊤))
  {Δ : List S.signature.SortType} {s : S.signature.SortType}

/-- 定理14.2で両経路の係数付き Law を比較する。全テスト、全入力を量化し、
係数変更後の翻訳項を直接評価することで恒等式を反映する。 -/
theorem polynomial_law_iff (L : PolynomialLaw k S.signature Δ s) :
    ((A.interpretationPullback i).pullback f).str.SatisfiesLaw (f.appTop.hom.comp c) L ↔
      (A.pullback f).str.SatisfiesLaw (f.appTop.hom.comp c) (translateArithmeticLaw i L) := by
  rw [pullback_interpretation, satisfiesLaw_interpretation_iff]

/-- 定理14.2の指定入力での可換式。係数付きの項をテストの射で引き戻すと、
引き戻した入力での翻訳項の値になる。 -/
theorem polynomial_value (g : W ⟶ X) {Z : Scheme.{u}} (h : Z ⟶ W)
    (x : Assignment (fun t => ModulePoint (A.str.carrier (i.onSort t)) g) Δ)
    (p : PolynomialTerm k S.signature Δ s) :
    modulePointPullback g h (A.str.carrier (i.onSort s))
        (((A.interpretationPullback i).str.arithmetic c g).value x p) =
      (A.str.arithmetic c (h ≫ g)).value
        ((x.map (fun t => modulePointPullback g h (A.str.carrier (i.onSort t)))).mapSorts i.onSort)
        (translateArithmetic i p) :=
  ((A.interpretationPullback i).str.arithmetic_test c g h p x).trans
    (A.arithmetic_interpretation i c (h ≫ g) _ p)

/-- 定理14.2の残差の可換式。出力の切断の差は係数写像に関して半線形に移り、
翻訳後の左右の順を保つ。 -/
theorem polynomial_residual (g : W ⟶ X) {Z : Scheme.{u}} (h : Z ⟶ W)
    (x : Assignment (fun t => ModulePoint (A.str.carrier (i.onSort t)) g) Δ)
    (L : PolynomialLaw k S.signature Δ s) :
    let E := A.str.carrier (i.onSort s)
    let M := (A.interpretationPullback i).str.arithmetic c g
    let N := A.str.arithmetic c (h ≫ g)
    let y : Assignment (A.str.toStructure Z (h ≫ g)).carrier (Δ.map i.onSort) :=
      (x.map (fun t => modulePointPullback g h (A.str.carrier (i.onSort t)))).mapSorts i.onSort
    testSectionMap g h E
        (modulePointTopEquiv E g (M.value x L.left) - modulePointTopEquiv E g (M.value x L.right)) =
      modulePointTopEquiv E (h ≫ g) (N.value y (translateArithmeticLaw i L).left) -
        modulePointTopEquiv E (h ≫ g) (N.value y (translateArithmeticLaw i L).right) := by
  intro E M N y
  rw [map_sub, ← testSectionMap_apply, ← testSectionMap_apply]
  exact congrArg₂ (fun a b => modulePointTopEquiv E (h ≫ g) a - modulePointTopEquiv E (h ≫ g) b)
    (polynomial_value i A c g h x L.left) (polynomial_value i A c g h x L.right)

end Arithmetic
end SHIGURE.Transport
