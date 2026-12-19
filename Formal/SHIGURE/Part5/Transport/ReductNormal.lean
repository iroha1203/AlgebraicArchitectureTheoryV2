import Formal.SHIGURE.Part5.Transport.ReductFunctor

/-!
# 構成14.10c　生記録の許容部分と全行列の正規形の制限

## Implementation notes

正規形を許容生記録へ移してから元の亜群に含める。逆元欄を含む全対象とその間の射が
宣言制限の前後で同じものとなることを関手として示す。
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

variable {D : Input k} (C : Plan D)

/-- 許容された両端では、宣言制限の後に逆元を含む比較が常に得られる。 -/
theorem valid_comparison {x y : Raw D R} {f : Label D R x.index y.index}
    (hx : valid D x) (hy : valid D y) (h : Matches (original C) x y f) :
    Corresponds (selected C) (rawSelect C x) (rawSelect C y) (labelSelect C f) :=
  (corresponds_iff (valid_select C hx) (valid_select C hy)).mpr (structural C h)

/-- 許容生記録の充満部分亜群を経由して正規形を展開する。 -/
def embed {t : Terms D} (h : Coherent t R) :
    letI := rawGroupoid D t h
    Record D R ⥤ Raw D R := by
  letI : Groupoid.{u} ((rawData D R).Data (indexedDiagramRuleShape D.spec).outputType) :=
    rawGroupoid D t h
  letI := rawGroupoid D t h
  exact expand D t h ⋙ (show ObjectProperty (Raw D R) from valid D).ι

/-- 全ての許容記録とその間の比較における宣言制限の一致。 -/
theorem embed_select (h : Coherent (original C) R) (g : Coherent (selected C) R)
    (hi : ∀ {A : Type u} [CommRing A] [Algebra k A] {a b : Raw (smaller C) A}
      {l : Label (smaller C) A a.index b.index}, Matches (selected C) a b l → units a → units b →
        (valid (smaller C) a ↔ valid (smaller C) b)) :
    letI := rawGroupoid D (original C) h
    letI := rawGroupoid (smaller C) (selected C) g
    Restriction.select C R ⋙ embed g = embed h ⋙ restrictRaw C h g hi := by
  letI := rawGroupoid D (original C) h
  letI := rawGroupoid (smaller C) (selected C) g
  refine Functor.hext (normal_select C) ?_
  intro x y f
  apply comparison_heq (P := Corresponds (selected C)) (normal_select C x) (normal_select C y)
  exact heq_of_eq (normalLabel_select C f)

end Reduct
end SHIGURE.Transport.Constraint
