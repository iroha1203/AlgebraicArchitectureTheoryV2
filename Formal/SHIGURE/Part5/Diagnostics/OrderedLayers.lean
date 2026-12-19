import Formal.SHIGURE.Part5.Diagnostics.OrderedThree
import Formal.SHIGURE.Part5.Diagnostics.OrderedProjection

/-!
# 構成16.2a　三被覆の所属列を保つ直接比較

## Implementation notes

粗・中間・細の順に所属列を左から組にする。最細の reading にも中間の所属列を残すので、
各段で `Prod.fst` が一段前の記録を復元する。直接射影と二段の射影の一致は
`project_comp` の定義上の等式であり、実現像の間に別の同型を挟まずに比較を合成できる。
-/

open CategoryTheory SHIGURE.DeclarationContext
universe u w x y y' y''
namespace SHIGURE.Diagnostic.Refinement

variable {S L : Type w} [Finite S] [Finite L] {W : L → Type x} (D : ReadingData S L W)
  {R₂ : Type y} {R₁ : Type y'} {R₀ : Type y''} (r : S → R₂) (p : R₂ → R₁) (q : R₁ → R₀)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (C M F : DeclarationCover U) [LinearOrder C.Index] [Finite C.Index]
  [LinearOrder M.Index] [Finite M.Index] [LinearOrder F.Index] [Finite F.Index]
  (refs : S → Set (Declaration P))

/-- 構成16.2a の三段階細分の主張。定義16.1 の有限 Source・Law 添字と診断係数環、
構成16.2a の宣言支持、原始観測とその射影、有限全順序付き被覆の弱単調な細分を使う。
各段の粗視化等式を `read_project` で得て、直接射影の比較が中間を経る合成に等しいことを示す。 -/
theorem compare_layers (a : F.Index → M.Index) (ha : Monotone a)
    (sub₁ : ∀ i, F.piece i ≤ M.piece (a i)) (j : M.Index → C.Index) (hj : Monotone j)
    (sub₂ : ∀ i, M.piece i ≤ C.piece (j i)) (Λ : Type*) [CommRing Λ] :
    let b₁ := fun x => (bits C refs x, bits M refs x)
    let b₂ := fun x => (b₁ x, bits F refs x)
    compare D r b₂ C F refs (q ∘ p ∘ r) (bits C refs) (j ∘ a) (hj.comp ha)
      (fun i => le_trans (sub₁ i) (sub₂ (a i)))
      (project D r b₂ (q ∘ p) (Prod.fst ∘ Prod.fst))
      (read_project D r b₂ (q ∘ p) (Prod.fst ∘ Prod.fst)) Λ =
      compare D (p ∘ r) b₁ C M refs (q ∘ p ∘ r) (bits C refs) j hj sub₂
        (project D (p ∘ r) b₁ q Prod.fst) (read_project D (p ∘ r) b₁ q Prod.fst) Λ ≫
      compare D r b₂ M F refs (p ∘ r) b₁ a ha sub₁
        (project D r b₂ p Prod.fst) (read_project D r b₂ p Prod.fst) Λ := by
  intro b₁ b₂
  exact compare_comp D r b₂ C M F refs (p ∘ r) b₁ (q ∘ p ∘ r) (bits C refs)
    a ha sub₁ j hj sub₂
    (project D r b₂ p Prod.fst) (read_project D r b₂ p Prod.fst)
    (project D (p ∘ r) b₁ q Prod.fst) (read_project D (p ∘ r) b₁ q Prod.fst) Λ

end SHIGURE.Diagnostic.Refinement
