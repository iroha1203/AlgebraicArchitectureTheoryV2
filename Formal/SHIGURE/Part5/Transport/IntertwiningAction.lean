import Formal.SHIGURE.Part5.Transport.ConstraintLabelProduct

/-!
# 構成14.10c　生記録に対する全ベクトルの作用

## Implementation notes

頂点で sort とベクトルを同時に保持する。階数の同定を含む行列の作用は
第8章の許容比較に使うものと同じで、Law や辺の保存条件に依存しない。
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


variable (D : Input k)

/-- 共通の図式形における元の理論。 -/
abbrev theory (i : D.Index) (v : D.shape.Vertex) :=
  theoryAtShape (D.spec i) D.shape (D.same i) v

/-- 頂点ごとに指定した元の階数。 -/
abbrev rank (i : D.Index) (v : D.shape.Vertex) :=
  rankAtShape (D.spec i) D.shape (D.same i) v

/-- 一つの頂点の各 sort のベクトルをタグ付きで集める。 -/
abbrev Point (i : D.Index) (v : D.shape.Vertex) (K : Type u) :=
  Σ s, Fin (rank D i v s) → K

/-- Law を仮定せずに項を評価できるよう、指定した翻訳の実際の項を保持する。 -/
structure Terms (D : Input k) where
  /-- 翻訳同型の指定された代表。 -/
  term {i j : D.Index} (a : i ⟶ j) (v : D.shape.Vertex) :
    Interpretation (theory D i v).obj (theory D j v).obj
  /-- 許容モデルに移ると元の理論射を表す。 -/
  represents {i j : D.Index} (a : i ⟶ j) (v : D.shape.Vertex) :
    Theory.ofInterpretation (term a v) = (D.original.theory.map a v).hom

variable {D} {i j l : D.Index}

/-- 全基底変換の各係数代数での作用。 -/
def act (f : Label D R i j) (v : D.shape.Vertex)
    (K : Type u) [CommRing K] [Algebra R K] : Point D i v K → Point D j v K :=
  basisPoints _ (D.original.rank_map f.arrow v) (f.basis v) K

/-- 単位ラベルは全ベクトルを固定する。 -/
theorem act_id (v : D.shape.Vertex) (K : Type u) [CommRing K] [Algebra R K] :
    act (Label.identity D R i) v K = id := by
  have e : Theory.sortMap (D.original.theory.map (𝟙 i) v).hom = id := by
    rw [D.original.theory.map_id, ObjectProperty.FullSubcategory.id_hom, Theory.sortMap_id]
  exact (basisPoints_congr_sort e (D.original.rank_map (𝟙 i) v) (fun _ => rfl)
    (1 : PolynomialBasisFamily R (rank D i v)) K).trans (basisPoints_one _ K)

/-- ラベルの積は全ベクトルの作用の合成。 -/
theorem act_trans (f : Label D R i j) (g : Label D R j l)
    (v : D.shape.Vertex) (K : Type u) [CommRing K] [Algebra R K] :
    act (f.trans g) v K = act g v K ∘ act f v K := by
  have e : Theory.sortMap (D.original.theory.map (f.arrow ≫ g.arrow) v).hom =
      Theory.sortMap (D.original.theory.map g.arrow v).hom ∘
        Theory.sortMap (D.original.theory.map f.arrow v).hom := by
    rw [D.original.theory.map_comp, ObjectProperty.FullSubcategory.comp_hom, Theory.sortMap_comp]
  refine (basisPoints_congr_sort e (D.original.rank_map _ v)
    (fun s => (D.original.rank_map g.arrow v _).trans (D.original.rank_map f.arrow v s))
      ((f.trans g).basis v) K).trans ?_
  exact basisPoints_comp _ _ (D.original.rank_map f.arrow v) (D.original.rank_map g.arrow v)
    (f.basis v) (g.basis v) K

/-- 係数を移した行列の評価は、同じ代数を元の係数で見た作用に一致する。 -/
theorem act_map (b : R →+* S) (f : Label D R i j) (v : D.shape.Vertex)
    (K : Type u) [CommRing K] [Algebra S K] :
    letI : Algebra R K := Algebra.compHom K b
    act (f.map b) v K = act f v K :=
  basisPoints_mapRing _ (D.original.rank_map f.arrow v) (f.basis v) b K


end Intertwining
end SHIGURE.Transport.Constraint
