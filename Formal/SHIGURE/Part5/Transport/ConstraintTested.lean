import Formal.SHIGURE.Part5.Transport.ConstraintLabelProduct

/-!
# 構成14.10c　全代数上で読む生の比較

## Implementation notes

Law が壊れた記録でも、係数を特殊化して許容される場合がある。
各テストで許容性を調べ、許容された両端では第8章の全行列比較をそのまま使う。
検査に失敗する場合は定義8.1 の指定する生の可換式を使う。
係数環を移すとテストは合成によって元のテストになる。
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

variable [Algebra k R] [Algebra k S] (D : Input k) (E : Equations D)

/-- 生記録の比較の全代数での検査。許容部分では方程式の表示を第8章の比較で固定する。 -/
def tested (x y : Raw D R) (f : Label D R x.index y.index) : Prop :=
  (¬ valid D x → matchesAll D E x y f) ∧
  ∀ {A : Type u} [CommRing A] [Algebra k A] (ρ : R →ₐ[k] A),
    (valid D (rawMap D ρ x) ↔ valid D (rawMap D ρ y)) ∧
    ∀ (p : valid D (rawMap D ρ x)) (q : valid D (rawMap D ρ y)),
      ∃ a : normal D A ⟨rawMap D ρ x,p⟩ ⟶ normal D A ⟨rawMap D ρ y,q⟩,
        normalLabel D a = f.map ρ.toRingHom

/-- テストを恒等射で読むと元の記録での比較不変性が得られる。 -/
theorem tested_invariant {x y : Raw D R} {f : Label D R x.index y.index}
    (h : tested D E x y f) : valid D x ↔ valid D y :=
  (h.2 (AlgHom.id k R)).1

/-- 恒等射でテストした行列は元の行列である。 -/
theorem label_id {i j : D.Index} (f : Label D R i j) :
    f.map (AlgHom.id k R).toRingHom = f := by
  apply Label.ext
  · rfl
  funext v s
  apply Units.ext
  rfl

/-- 任意の正規形の比較は生の全テストに通る。 -/
theorem tested_normal {x y : Record D R} (g : x ⟶ y) :
    tested D E ((normal D R).symm x).val ((normal D R).symm y).val (normalLabel D g) := by
  refine ⟨fun h => False.elim (h ((normal D R).symm x).property),?_⟩
  intro A _ _ ρ
  exact ⟨iff_of_true (valid_map D ρ ((normal D R).symm x).property)
    (valid_map D ρ ((normal D R).symm y).property),
    fun _ _ => ⟨(send D ρ).map g, normalLabel_change D ρ g⟩⟩

/-- 許容部分の任意の比較から元の正規形間の比較を過不足なく回復する。 -/
theorem tested_iff {x y : Raw D R} (p : valid D x) (q : valid D y)
    (f : Label D R x.index y.index) :
    tested D E x y f ↔ ∃ g : normal D R ⟨x,p⟩ ⟶ normal D R ⟨y,q⟩, normalLabel D g = f := by
  constructor
  · intro h
    obtain ⟨g,e⟩ := (h.2 (AlgHom.id k R)).2 p q
    exact ⟨g,e.trans (label_id D f)⟩
  · rintro ⟨g,rfl⟩
    exact tested_normal D E g

/-- 非平坦な係数変更でも、許容性を反映させずに比較を送る。 -/
theorem tested_map (b : R →ₐ[k] S) {x y : Raw D R} {f : Label D R x.index y.index}
    (h : tested D E x y f) :
    tested D E (rawMap D b x) (rawMap D b y) (f.map b.toRingHom) := by
  refine ⟨fun hn => matchesAll_map D E b (h.1 (fun hx => hn (valid_map D b hx))),?_⟩
  intro A _ _ ρ
  exact h.2 (ρ.comp b)

end SHIGURE.Transport.Constraint
