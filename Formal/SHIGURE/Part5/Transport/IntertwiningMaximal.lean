import Formal.SHIGURE.Part5.Transport.IntertwiningQualified

/-!
# 構成14.10c　比較不変な指定と全生比較の照合

## Implementation notes

定義8.1 の比較不変性が成り立つ各係数環の指定と、個々の比較に対する行列の計算を区別する。
後者は許容判定を使わずに成立する。単元の逆元欄を含める場合にも、各行先で不変性を
満たす比較はすべて対応に含まれる。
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
open PolynomialIndexedBasisReindex PolynomialIndexedMatrixComparisons
open PolynomialTotalTerminals PolynomialIndexedNativeComparisons
namespace Intertwining
variable [Algebra k R] [Algebra k S] [Algebra k U]

variable {D : Input k} {t : Terms D} {x y : Raw D R}
  {f : Label D R x.index y.index}

/-- 特殊化ごとの独立な判定に合う比較は、構造比較と逆元・許容性の保存を満たす最大の指定。 -/
theorem maximal (h : Matches t x y f) :
    Corresponds t x y f ↔
      ∀ {A : Type u} [CommRing A] [Algebra k A] (ρ : R →ₐ[k] A),
        Matches t (rawMap D ρ x) (rawMap D ρ y) (f.map ρ.toRingHom) ∧
        (units (rawMap D ρ x) ↔ units (rawMap D ρ y)) ∧
        (valid D (rawMap D ρ x) ↔ valid D (rawMap D ρ y)) :=
  ⟨fun q {_} [_] [_] ρ => ⟨matches_map ρ h,q.2 ρ⟩,fun l => ⟨h,fun ρ => (l ρ).2⟩⟩


/-- 逆元欄を含む比較の係数作用と、全構造比較の係数作用は同じ行列を与える。 -/
theorem allFunctor_rawFunctor (c : Coherent t R) (d : Coherent t S) (b : R →ₐ[k] S)
    (h : Corresponds t x y f) :
    letI := rawGroupoid D t c
    letI := rawGroupoid D t d
    ((rawFunctor D t c d b).map (X := x) (Y := y) ⟨f,h⟩).val =
      (letI := allGroupoid c
       letI := allGroupoid d
       ((allFunctor c d b).map (X := x) (Y := y) ⟨f,h.1⟩).val) := rfl


end Intertwining
end SHIGURE.Transport.Constraint
