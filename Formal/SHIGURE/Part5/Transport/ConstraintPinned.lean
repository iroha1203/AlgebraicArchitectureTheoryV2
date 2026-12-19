import Formal.SHIGURE.Part5.Transport.ConstraintRawGroupoid
import Formal.SHIGURE.Part5.Transport.ConstraintTest

/-!
# 構成14.10c　固定基底での比較方程式

## Implementation notes

基底を全て固定すると比較行列は恒等行列で、記録の全成分が一致する。
固定翻訳を与える一対象の添字亜群上で、実際の座標方程式から両方向を証明する。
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

open MvPolynomial
variable (P : PolynomialDiagramSpec k)

/-- 固定基底での二記録の成分差と、比較行列の成分と単位行列の成分との差。 -/
def pinned : Equations (single P) := fun {i j} _ =>
  Set.range (fun c : RawSlot (single P) i =>
    X (.inl c) - X (.inr (.inl (show RawSlot (single P) j from c)))) ∪
  Set.range (fun c : MatrixSlot (single P) i =>
    X (.inr (.inr c)) - C (matrixValues (single P) (i := i) (R := k) 1 c))

variable [Algebra k R]

/-- 単位行列の全成分を移すと、逆方向も含め、同じ単位行列の成分になる。 -/
private theorem unit_entry (i : (single P).Index) (c : MatrixSlot (single P) i) :
    algebraMap k R (matrixValues (single P) (i := i) (R := k) 1 c) =
      matrixValues (single P) (i := i) (R := R) 1 c := by
  have h := congrArg (fun g : Basis (single P) R i => matrixValues (single P) g c)
    (mapBasis_one (single P) (algebraMap k R) (i := i))
  rcases c with ⟨v,s,_ | _,a,d⟩ <;> exact h

/-- 座標差が消えることと固定基底の比較条件との同値。 -/
theorem pinned_iff (x y : Raw (single P) R) (f : Label (single P) R x.index y.index) :
    matchesAll (single P) (pinned P) x y f ↔ x = y ∧ f.basis = 1 := by
  constructor
  · intro h
    have coordinates (c : RawSlot (single P) x.index) :
        rawValues (single P) x c = rawValues (single P) y c := by
      have e := h _ (Or.inl ⟨c,rfl⟩)
      rw [map_sub, aeval_X, aeval_X, sub_eq_zero] at e
      exact e
    constructor
    · have d : x.data = y.data :=
        (P.rawCoordinateEquiv R).injective (funext fun c => coordinates (.inl c))
      have t : x.inverse = y.inverse := funext fun c => coordinates (.inr c)
      rcases x with ⟨⟨⟨⟩⟩,a,b⟩
      rcases y with ⟨⟨⟨⟩⟩,c,e⟩
      cases d
      cases t
      rfl
    · funext v s
      apply Units.ext
      ext a d
      have e := h _ (Or.inr ⟨⟨v,s,false,a,d⟩,rfl⟩)
      rw [map_sub, aeval_X, aeval_C, sub_eq_zero, unit_entry] at e
      exact e
  · rintro ⟨rfl,h⟩ _ (⟨c,rfl⟩ | ⟨c,rfl⟩)
    · rw [map_sub, aeval_X, aeval_X, sub_eq_zero]
      rfl
    · rw [map_sub, aeval_X, aeval_C, sub_eq_zero, unit_entry]
      exact congrArg (fun g => matrixValues (single P) g c) h


/-- 恒等行列の積と逆を使い、固定基底の比較方程式の閉性を確かめる。 -/
theorem pinned_closed (R : Type u) [CommRing R] [Algebra k R] :
    Closed (single P) (pinned P) R where
  identity x := (pinned_iff P x x _).2 ⟨rfl,rfl⟩
  comp {x y z f g} hf hg := by
    obtain ⟨ex,hf⟩ := (pinned_iff P x y f).1 hf
    obtain ⟨ey,hg⟩ := (pinned_iff P y z g).1 hg
    apply (pinned_iff P x z _).2
    refine ⟨ex.trans ey,?_⟩
    change pullBasis (single P) f.arrow g.basis * f.basis = 1
    rw [hf, hg, pullBasis_one, one_mul]
  inverse {x y f} hf := by
    obtain ⟨e,hf⟩ := (pinned_iff P x y f).1 hf
    refine (pinned_iff P y x _).2 ⟨e.symm,?_⟩
    change (pullBasis (single P) (inv f.arrow) f.basis)⁻¹ = 1
    rw [hf, pullBasis_one, inv_one]

/-- 固定基底では任意の追加等式・単元条件に対して許容性が不変となる。 -/
theorem pinned_invariant (R : Type u) [CommRing R] [Algebra k R] :
    Invariant (single P) (pinned P) R := by
  intro x y f h
  rw [((pinned_iff P x y f).1 h).1]

end SHIGURE.Transport.Constraint
