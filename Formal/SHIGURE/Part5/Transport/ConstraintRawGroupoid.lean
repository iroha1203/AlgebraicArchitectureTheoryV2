import Formal.SHIGURE.Part5.Transport.ConstraintEquations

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

variable [Algebra k R] [Algebra k S]

/-- 恒等・合成・逆に閉じた全行列比較から生記録の亜群を作る。 -/
def rawGroupoid (h : Closed D E R) : Groupoid.{u} (Raw D R) where
  Hom x y := {f : Label D R x.index y.index // matchesAll D E x y f}
  id x := ⟨_,h.identity x⟩
  comp f g := ⟨_,h.comp f.property g.property⟩
  id_comp f := Subtype.ext (Label.identity_trans f.val)
  comp_id f := Subtype.ext (Label.trans_identity f.val)
  assoc f g l := Subtype.ext (Label.trans_assoc f.val g.val l.val)
  inv f := ⟨_,h.inverse f.property⟩
  inv_comp f := Subtype.ext (Label.symm_trans f.val)
  comp_inv f := Subtype.ext (Label.trans_symm f.val)

/-- 設定14.9(1)。どちらの記録も許容されるとは限らない生記録全体の関手。 -/
def rawFunctor (h : Closed D E R) (h' : Closed D E S) (b : R →ₐ[k] S) :
    letI := rawGroupoid D E h
    letI := rawGroupoid D E h'
    Raw D R ⥤ Raw D S := by
  letI := rawGroupoid D E h
  letI := rawGroupoid D E h'
  exact {
    obj := rawMap D b
    map f := ⟨_,matchesAll_map D E b f.property⟩
    map_id x := Subtype.ext (Label.map_identity b.toRingHom x.index)
    map_comp f g := Subtype.ext (Label.map_trans b.toRingHom f.val g.val) }

end SHIGURE.Transport.Constraint
