import Formal.SHIGURE.Part5.Transport.ConstraintTested

/-!
# 構成14.10c　生記録の比較亜群と許容部分

## Implementation notes

定義8.1 が与える、各係数環内の比較の閉性だけを用いて亜群を組み立てる。
係数環をまたぐ性質を入力に含めない。追加条件の比較不変性は定義8.5 の指定であり、
任意の座標条件が全ての基底変換で保たれるとは仮定しない。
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

variable (D : Input k) (E : Equations D)

/-- 定義8.1 の比較亜群が満たす、同一の係数環内の三つの閉性。 -/
structure Closed (R : Type u) [CommRing R] [Algebra k R] : Prop where
  /-- 単位行列は全ての生記録を保つ。 -/
  identity (x : Raw D R) : matchesAll D E x x (Label.identity D R x.index)
  /-- 翻訳に沿って積を取った行列も可換式を満たす。 -/
  comp {x y z : Raw D R} {f : Label D R x.index y.index} {g : Label D R y.index z.index} :
    matchesAll D E x y f → matchesAll D E y z g → matchesAll D E x z (f.trans g)
  /-- 逆行列も逆向きの可換式を満たす。 -/
  inverse {x y : Raw D R} {f : Label D R x.index y.index} :
    matchesAll D E x y f → matchesAll D E y x f.symm

/-- 指定比較が許容部分を保つという定義8.1・8.5 の条件。 -/
def Invariant (R : Type u) [CommRing R] [Algebra k R] : Prop :=
  ∀ {x y : Raw D R} {f : Label D R x.index y.index}, matchesAll D E x y f →
    (valid D x ↔ valid D y)




/-- 逆比較の行列を移すと、移した行列の逆になる。 -/
theorem label_symm_map {i j : D.Index} (b : R →+* S) (f : Label D R i j) :
    f.symm.map b = (f.map b).symm := by
  have e : (f.symm.map b).trans (f.map b) = Label.identity D S j := by
    rw [← Label.map_trans, Label.symm_trans, Label.map_identity]
  calc
    f.symm.map b = (f.symm.map b).trans ((f.map b).trans (f.map b).symm) := by
      rw [Label.trans_symm, Label.trans_identity]
    _ = _ := by rw [← Label.trans_assoc, e, Label.identity_trans]

variable [Algebra k R]

/-- 生記録の恒等比較は各テストで許容性と単位行列を保つ。 -/
theorem tested_identity (h : Closed D E R) (x : Raw D R) :
    tested D E x x (Label.identity D R x.index) := by
  refine ⟨fun _ => h.identity x,?_⟩
  intro A _ _ ρ
  refine ⟨Iff.rfl,fun p _ => ⟨𝟙 _,?_⟩⟩
  rw [normalLabel_id, Label.map_identity]
  rfl

/-- 全代数上で課した行列の合成条件。 -/
theorem tested_comp (h : Closed D E R) {x y z : Raw D R}
    {f : Label D R x.index y.index} {g : Label D R y.index z.index}
    (hf : tested D E x y f) (hg : tested D E y z g) : tested D E x z (f.trans g) := by
  refine ⟨fun nx => h.comp (hf.1 nx) (hg.1 (mt (tested_invariant D E hf).mpr nx)),?_⟩
  intro A _ _ ρ
  refine ⟨(hf.2 ρ).1.trans (hg.2 ρ).1,?_⟩
  intro p r
  have q := (hf.2 ρ).1.mp p
  obtain ⟨a,ea⟩ := (hf.2 ρ).2 p q
  obtain ⟨b,eb⟩ := (hg.2 ρ).2 q r
  exact ⟨a ≫ b,by rw [normalLabel_comp,ea,eb,Label.map_trans]⟩

/-- 許容性の対称性と逆比較の全代数上の条件。 -/
theorem tested_inverse (h : Closed D E R) {x y : Raw D R} {f : Label D R x.index y.index}
    (hf : tested D E x y f) : tested D E y x f.symm := by
  refine ⟨fun ny => h.inverse (hf.1 (mt (tested_invariant D E hf).mp ny)),?_⟩
  intro A _ _ ρ
  refine ⟨(hf.2 ρ).1.symm,?_⟩
  intro q p
  obtain ⟨a,ea⟩ := (hf.2 ρ).2 p q
  exact ⟨inv a,by rw [normalLabel_inv,ea,label_symm_map]⟩

end SHIGURE.Transport.Constraint
