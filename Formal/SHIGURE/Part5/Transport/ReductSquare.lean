import Formal.SHIGURE.Part5.Transport.ReductSpecified

/-!
# 構成14.10c　全生記録の比較と係数変更の可換性

## Implementation notes

対象は各座標で一致する。射は全ての行列と翻訳を読み、同じ制限された比較を与えることを示す。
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
open Restriction Intertwining PolynomialIndexedNativeComparisons
namespace Reduct
variable [Algebra k R] [Algebra k S] [Algebra k U]

variable {D : Input k} (C : Plan D) (h : Coherent (original C) R) (g : Coherent (selected C) R)
  (h' : Coherent (original C) S) (g' : Coherent (selected C) S)

/-- 設定14.9(4) の全構造比較の可換式。 -/
theorem all_square (b : R →ₐ[k] S) :
    letI := allGroupoid h
    letI := allGroupoid g
    letI := allGroupoid h'
    letI := allGroupoid g'
    restrictAll C h g ⋙ allFunctor g g' b = allFunctor h h' b ⋙ restrictAll C h' g' := by
  letI := allGroupoid h
  letI := allGroupoid g
  letI := allGroupoid h'
  letI := allGroupoid g'
  refine Functor.hext (fun x => (rawSelect_change C b x).symm) ?_
  intro x y f
  apply comparison_heq (P := Matches (selected C)) (rawSelect_change C b x).symm
    (rawSelect_change C b y).symm
  exact heq_of_eq (labelSelect_map C b.toRingHom f.val).symm

/-- 設定14.9(4) の逆元欄を含む記録の可換式。 -/
theorem raw_square (b : R →ₐ[k] S)
    (hi : ∀ {A : Type u} [CommRing A] [Algebra k A] {a b : Raw (smaller C) A}
      {l : Label (smaller C) A a.index b.index}, Matches (selected C) a b l → units a → units b →
        (valid (smaller C) a ↔ valid (smaller C) b)) :
    letI := rawGroupoid D (original C) h
    letI := rawGroupoid (smaller C) (selected C) g
    letI := rawGroupoid D (original C) h'
    letI := rawGroupoid (smaller C) (selected C) g'
    restrictRaw C h g hi ⋙ rawFunctor (smaller C) (selected C) g g' b =
      rawFunctor D (original C) h h' b ⋙ restrictRaw C h' g' hi := by
  letI := rawGroupoid D (original C) h
  letI := rawGroupoid (smaller C) (selected C) g
  letI := rawGroupoid D (original C) h'
  letI := rawGroupoid (smaller C) (selected C) g'
  exact specified_square C h g h' g' b (restrictRaw C h g hi) (restrictRaw C h' g' hi)
    (fun _ => rfl) (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

end Reduct
end SHIGURE.Transport.Constraint
