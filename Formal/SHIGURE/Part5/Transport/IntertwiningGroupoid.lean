import Formal.SHIGURE.Part5.Transport.IntertwiningClosure
import Formal.SHIGURE.Part5.Transport.IntertwiningMap

/-!
# 構成14.10c　全生比較の亜群と係数変更

## Implementation notes

定義8.1 の同一環内の閉性のもとで、構造・辺・宣言の可換式だけからなる
全比較の関手を作る。許容部分の判定を一切使わない。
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

variable {D : Input k} {t : Terms D}

/-- 同じ環で可換式が恒等と積に閉じる指定は、代表の整合と同値。 -/
theorem coherent_iff : Coherent t R ↔
    (∀ x : Raw D R, Matches t x x (Label.identity D R x.index)) ∧
    (∀ {x y z : Raw D R} {f : Label D R x.index y.index} {g : Label D R y.index z.index},
      Matches t x y f → Matches t y z g → Matches t x z (f.trans g)) :=
  ⟨fun c => ⟨identity c,fun a b => product c a b⟩,
    fun h => ⟨fun x => (h.1 x).1.primitive,fun a b => (h.2 a b).1.primitive⟩⟩

/-- 定義8.5 の原始写像、状態、固定同定、保持パラメータを保つ全比較。 -/
def allGroupoid (c : Coherent t R) : Groupoid.{u} (Raw D R) where
  Hom x y := {f : Label D R x.index y.index // Matches t x y f}
  id x := ⟨_,identity c x⟩
  comp f g := ⟨_,product c f.property g.property⟩
  id_comp f := Subtype.ext (Label.identity_trans f.val)
  comp_id f := Subtype.ext (Label.trans_identity f.val)
  assoc f g l := Subtype.ext (Label.trans_assoc f.val g.val l.val)
  inv f := ⟨_,matches_symm f.property⟩
  inv_comp f := Subtype.ext (Label.symm_trans f.val)
  comp_inv f := Subtype.ext (Label.trans_symm f.val)

/-- 全ての生記録の間で定義8.5 の構造比較を移す関手。 -/
def allFunctor [Algebra k R] [Algebra k S] (c : Coherent t R) (d : Coherent t S)
    (b : R →ₐ[k] S) :
    letI := allGroupoid c
    letI := allGroupoid d
    Raw D R ⥤ Raw D S := by
  letI := allGroupoid c
  letI := allGroupoid d
  exact {
    obj := rawMap D b
    map f := ⟨_,matches_map b f.property⟩
    map_id x := Subtype.ext (Label.map_identity b.toRingHom x.index)
    map_comp f g := Subtype.ext (Label.map_trans b.toRingHom f.val g.val) }


end Intertwining
end SHIGURE.Transport.Constraint
