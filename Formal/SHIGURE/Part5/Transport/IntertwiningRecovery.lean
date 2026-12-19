import Formal.SHIGURE.Part5.Transport.IntertwiningNormal
import Formal.SHIGURE.Part5.Transport.IntertwiningIso

/-!
# 構成14.10c　許容部分での比較の必要十分条件

## Implementation notes

第8章の意味側の同型を合成して候補の行列比較へ戻す。行列は全ベクトル上での
評価から一意に復元されるので、比較条件の充足を仮定する必要はない。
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
variable {D : Input k} [Algebra k R]
variable {x y : Record D R} {f : Label D R x.1 y.1}

omit [Algebra k R] in
/-- 同一の翻訳で全代数上のベクトル作用が等しければラベルも等しい。 -/
theorem act_ext {i j : D.Index} {a b : Label D R i j} (e : a.arrow = b.arrow)
    (h : ∀ v (K : Type u) [CommRing K] [Algebra R K], act a v K = act b v K) : a = b := by
  rcases a with ⟨a,g⟩
  rcases b with ⟨b,l⟩
  change a = b at e
  subst b
  apply Label.ext
  · rfl
  exact funext fun v => basisPoints_injective _ (D.original.rank_map a v) (h v)

/-- 原始保存と辺および固定名の可換式から第8章の比較を復元する。 -/
theorem recover {t : Terms D} (h : Matches t (underlying x) (underlying y) f) :
    ∃ g : x ⟶ y, normalLabel D g = f := by
  choose a hb hg using vertex_iso (x := x) (y := y) h
  let b := fun v => (a v).hom
  let c : Comparison D.original.theory.toTheoryIndex (D.original.nativeData (R := R))
      (indexedCandidateObject D.spec x) (indexedCandidateObject D.spec y) := {
    index := f.arrow
    vertexIso := a
    vertex_base := hb
    square e := (square_iff f b hb hg e).mp (h.1.square e)
    shared_source := (pins_iff x y f b hg D.original.sharedSource).mp h.1.source
    shared_target := (pins_iff x y f b hg D.original.sharedTarget).mp h.1.target
    fixed := (pins_iff x y f b hg D.original.fixed).mp h.1.fixed
    parameter := (parameter_iff x y f b hg).mp h.1.parameter }
  let g : x ⟶ y := MatrixComparison.ofNative
    (ranks := originalRanks D.spec D.shape D.same D.original) c
  have eg : g.toNative = c := MatrixComparison.toNative_ofNative _
  refine ⟨g,act_ext rfl ?_⟩
  intro v K _ _
  have eq := act_normal g v K
  rw [eg] at eq
  exact eq.trans (hg v K).symm

/-- 許容された生記録間の比較は正規形の全比較と一対一に対応する。 -/
theorem matches_iff (t : Terms D) {a b : Raw D R} (ha : valid D a) (hb : valid D b)
    (l : Label D R a.index b.index) :
    Matches t a b l ↔
      ∃! g : normal D R ⟨a,ha⟩ ⟶ normal D R ⟨b,hb⟩, normalLabel D g = l := by
  constructor
  · intro h
    obtain ⟨g,e⟩ := recover (x := normal D R ⟨a,ha⟩) (y := normal D R ⟨b,hb⟩) (f := l) h
    exact ⟨g,e,fun _ he => normalLabel_injective D (he.trans e.symm)⟩
  · rintro ⟨g,rfl,_⟩
    exact matches_normal t g


end Intertwining
end SHIGURE.Transport.Constraint
