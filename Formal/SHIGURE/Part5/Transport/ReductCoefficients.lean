import Formal.SHIGURE.Part5.Transport.ReductFunctor

/-!
# 構成14.10c　生記録の係数関手の単位と合成

## Implementation notes

行列と配列の等式をそれぞれの亜群の射に戻す。閉性の証明の選択に条件を課さない。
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

variable {D : Input k} {t : Terms D}
  (h : Coherent t R) (g : Coherent t S) (l : Coherent t U)

/-- 全構造比較の係数関手の単位則。 -/
theorem all_id :
    letI := allGroupoid h
    allFunctor h h (AlgHom.id k R) = 𝟭 (Raw D R) := by
  letI := allGroupoid h
  refine Functor.hext (rawMap_id D) ?_
  intro x y f
  apply comparison_heq (P := Matches t) (rawMap_id D x) (rawMap_id D y)
  exact heq_of_eq (labelMap_id f.val)

/-- 全構造比較の係数関手の合成則。 -/
theorem all_comp (b : R →ₐ[k] S) (c : S →ₐ[k] U) :
    letI := allGroupoid h
    letI := allGroupoid g
    letI := allGroupoid l
    allFunctor h g b ⋙ allFunctor g l c = allFunctor h l (c.comp b) := by
  letI := allGroupoid h
  letI := allGroupoid g
  letI := allGroupoid l
  refine Functor.hext (rawMap_comp D b c) ?_
  intro x y f
  apply comparison_heq (P := Matches t) (rawMap_comp D b c x) (rawMap_comp D b c y)
  exact heq_of_eq (labelMap_comp b.toRingHom c.toRingHom f.val)

/-- 逆元欄を含む比較の係数関手の単位則。 -/
theorem raw_id :
    letI := rawGroupoid D t h
    rawFunctor D t h h (AlgHom.id k R) = 𝟭 (Raw D R) := by
  letI := rawGroupoid D t h
  refine Functor.hext (rawMap_id D) ?_
  intro x y f
  apply comparison_heq (P := Corresponds t) (rawMap_id D x) (rawMap_id D y)
  exact heq_of_eq (labelMap_id f.val)

/-- 逆元欄を含む比較の係数関手の合成則。 -/
theorem raw_comp (b : R →ₐ[k] S) (c : S →ₐ[k] U) :
    letI := rawGroupoid D t h
    letI := rawGroupoid D t g
    letI := rawGroupoid D t l
    rawFunctor D t h g b ⋙ rawFunctor D t g l c = rawFunctor D t h l (c.comp b) := by
  letI := rawGroupoid D t h
  letI := rawGroupoid D t g
  letI := rawGroupoid D t l
  refine Functor.hext (rawMap_comp D b c) ?_
  intro x y f
  apply comparison_heq (P := Corresponds t) (rawMap_comp D b c x) (rawMap_comp D b c y)
  exact heq_of_eq (labelMap_comp b.toRingHom c.toRingHom f.val)


variable {T : Type u} [CommRing T] [Algebra k T] (m : Coherent t T)
  {b : R →ₐ[k] S} {c : S →ₐ[k] U} {a : R →ₐ[k] T} {d : T →ₐ[k] U} (e : c.comp b = d.comp a)
include e

/-- 全構造比較に対する設定14.9(4) の係数正方形。 -/
theorem all_coefficient_square :
    letI := allGroupoid h
    letI := allGroupoid g
    letI := allGroupoid l
    letI := allGroupoid m
    allFunctor h g b ⋙ allFunctor g l c =
      allFunctor h m a ⋙ allFunctor m l d := by
  letI := allGroupoid h
  letI := allGroupoid g
  letI := allGroupoid l
  letI := allGroupoid m
  rw [all_comp, all_comp, e]

/-- 逆元欄を含む比較に対する設定14.9(4) の係数正方形。 -/
theorem raw_coefficient_square :
    letI := rawGroupoid D t h
    letI := rawGroupoid D t g
    letI := rawGroupoid D t l
    letI := rawGroupoid D t m
    rawFunctor D t h g b ⋙ rawFunctor D t g l c =
      rawFunctor D t h m a ⋙ rawFunctor D t m l d := by
  letI := rawGroupoid D t h
  letI := rawGroupoid D t g
  letI := rawGroupoid D t l
  letI := rawGroupoid D t m
  rw [raw_comp, raw_comp, e]

end Reduct
end SHIGURE.Transport.Constraint
