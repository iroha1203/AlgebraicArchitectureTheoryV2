import Formal.SHIGURE.Part5.Geometry.CopyRealization

/-!
# 定理16.27　任意の有限表示代数上の構成可能関数の実現

## Implementation notes

表示を選ぶ量化を診断係数体や幾何点より先に置く。指定の有限列と関数から
セルと読み出しを作る部分は定理D.3 の構成をそのまま用い、零関数の場合にも
空の直和を同じ手順で扱う。
-/

open CategoryTheory AlgebraicGeometry
noncomputable section
namespace SHIGURE.Diagnostic.Copies

/-- 定理16.27 の存在。有限表示代数と有限列の零・非零分割上での定値性だけから
一つの原始表示を選び、同じ生成元付き実現スキームとその読み出しで全ての
診断係数体と全幾何点に対して一次次元を実現する。 -/
theorem exists_realization (k : Type) [CommRing k] {A : Type} [CommRing A] [Algebra k A]
    [Algebra.FinitePresentation k A] {n : ℕ} (a : Fin n → A) (β : PrimeSpectrum A → ℕ)
    (hb : ∀ x y : PrimeSpectrum A, (∀ i, a i ∈ x.asIdeal ↔ a i ∈ y.asIdeal) → β x = β y) :
    ∃ (m q : ℕ) (P : Algebra.Presentation k A (Fin m) (Fin q)),
      ∀ (Λ : Type) [Field Λ] (Ω : Type) [Field Ω] [IsAlgClosed Ω]
        (x : Spec (.of Ω) ⟶ Spec (.of A)),
        Module.finrank Λ
          ((realizationFiber P a β Λ (x ≫ (Line.schemeIso P).inv.left)).homology 1) =
          β (x (⊥ : PrimeSpectrum Ω)) := by
  let P := Algebra.Presentation.ofFinitePresentation k A
  refine ⟨_, _, P, ?_⟩
  intro Λ _ Ω _ _ x
  exact finrank_realizationFiber P a β Λ x hb

/-- 定理16.27 の零関数。空のセル系を同じ実現スキームで用いる。 -/
theorem finrank_realizationFiber_zero {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    {m q n : ℕ} (P : Algebra.Presentation k A (Fin m) (Fin q))
    (a : Fin n → A) (Λ : Type) [Field Λ] {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ Spec (.of A)) :
    Module.finrank Λ
      ((realizationFiber P a 0 Λ (x ≫ (Line.schemeIso P).inv.left)).homology 1) = 0 :=
  finrank_realizationFiber P a 0 Λ x (fun _ _ _ => rfl)

end SHIGURE.Diagnostic.Copies
