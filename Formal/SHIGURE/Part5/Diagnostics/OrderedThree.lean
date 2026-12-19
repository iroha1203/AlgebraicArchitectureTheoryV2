import Formal.SHIGURE.Part5.Diagnostics.OrderedComparison
import Formal.SHIGURE.Part5.Diagnostics.OrderedComp
import Formal.SHIGURE.Part5.Diagnostics.OrderedProjection

/-!
# 構成16.2a　三段階の細分による比較の合成

## Implementation notes

各段の被覆で同じ宣言支持を使い、粗視化は実現像上の写像として与える。
これにより `project` による所属列の射影と、同じ分解式を満たす別の表示をともに扱える。
セル像を命題16.2 の恒等対応または合成に同定してから比較の等式を適用する。
-/

open CategoryTheory SHIGURE.DeclarationContext
universe u w x y z y' z' y'' z''
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

variable {S L : Type w} [Finite S] [Finite L] {W : L → Type x} (D : ReadingData S L W)
  {R : Type y} {B : Type z} (r : S → R) (b : S → B)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (C M F : DeclarationCover U) [LinearOrder C.Index] [Finite C.Index]
  [LinearOrder M.Index] [Finite M.Index] [LinearOrder F.Index] [Finite F.Index]
  (refs : S → Set (Declaration P))
  {R' : Type y'} {B' : Type z'} (s : S → R') (c : S → B')
  {R'' : Type y''} {B'' : Type z''} (t : S → R'') (d : S → B'')

/-- 構成16.2a の `compare` を、同じセル像を持つ命題16.2 の比較に同定する API。
被覆の細分と弱単調性は構成の入力で、粗視化等式は `read_project` で得られる。 -/
theorem compare_eq (a : F.Index → C.Index) (ha : Monotone a)
    (sub : ∀ i, F.piece i ≤ C.piece (a i))
    (ρ : Set.range (raw D r b) → Set.range (raw D s c))
    (hρ : read D s c = ρ ∘ read D r b) (Λ : Type*) [CommRing Λ]
    {m : CellMap (Ordered.cells F.Index) (Ordered.cells C.Index)}
    {hm : m.Compatible} {hs : m.MapsSupport ρ (input D r b F refs).support
      (input D s c C refs).support} (e : Ordered.map a = m) :
    compare D r b C F refs s c a ha sub ρ hρ Λ =
      Input.comparison (input D r b F refs) (input D s c C refs) Λ m ρ hρ hm hs := by
  cases e
  rfl

/-- 構成16.2a の有限被覆、指定式、原始観測と所属列をそのまま使う恒等細分では、
命題16.2 の恒等則により `compare` は診断複体の恒等射となる。 -/
theorem compare_id (Λ : Type*) [CommRing Λ] :
    compare D r b F F refs r b id monotone_id (fun _ => le_rfl) id rfl Λ =
      𝟙 ((input D r b F refs).complex Λ) := by
  refine Eq.trans ?_ (Input.comparison_identity (input D r b F refs) Λ)
  exact compare_eq D r b F F refs r b id monotone_id (fun _ => le_rfl) id rfl Λ
    (Ordered.map_id F.Index)

/-- 構成16.2a の三段階細分で、粗から細への直接比較は中間を経る比較に等しい。
有限全順序、弱単調性、被覆元の包含は各細分の入力であり、
二つの粗視化等式には各段の `read_project` を使える。 -/
theorem compare_comp (a : F.Index → M.Index) (ha : Monotone a)
    (sub₁ : ∀ i, F.piece i ≤ M.piece (a i)) (j : M.Index → C.Index) (hj : Monotone j)
    (sub₂ : ∀ i, M.piece i ≤ C.piece (j i))
    (ρ : Set.range (raw D r b) → Set.range (raw D s c))
    (hρ : read D s c = ρ ∘ read D r b)
    (σ : Set.range (raw D s c) → Set.range (raw D t d))
    (hσ : read D t d = σ ∘ read D s c) (Λ : Type*) [CommRing Λ] :
    compare D r b C F refs t d (j ∘ a) (hj.comp ha)
      (fun i => le_trans (sub₁ i) (sub₂ (a i))) (σ ∘ ρ) (by rw [hσ, hρ]; rfl) Λ =
      compare D s c C M refs t d j hj sub₂ σ hσ Λ ≫
        compare D r b M F refs s c a ha sub₁ ρ hρ Λ := by
  refine Eq.trans ?_ (Input.comparison_thenMap (input D r b F refs) (input D s c M refs)
    (input D t d C refs) Λ (Ordered.map a) (Ordered.map j) ρ σ hρ (Ordered.map_compatible ha)
    (maps_support D r b M F refs s c a ha sub₁ ρ hρ) hσ (Ordered.map_compatible hj)
    (maps_support D s c C M refs t d j hj sub₂ σ hσ))
  exact compare_eq D r b C F refs t d (j ∘ a) (hj.comp ha)
    (fun i => le_trans (sub₁ i) (sub₂ (a i))) (σ ∘ ρ) (by rw [hσ, hρ]; rfl) Λ
    (Ordered.map_comp hj a)

end SHIGURE.Diagnostic.Refinement
