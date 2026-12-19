import Formal.SHIGURE.Part5.Diagnostics.ConfluenceUnion
import Formal.SHIGURE.Part5.Diagnostics.ConfluenceInput
import Formal.SHIGURE.Part5.Diagnostics.ConfluenceTotal

/-!
# 命題16.10　同じ式の実現値の多重合流

## Implementation notes

各実現値の逆像を `mayerVietoris` の領域族として使う。交差は可視セルの共通部分なので、
各値を実現する Source は個別に取る。同じ点で全ての値を実現させると、異なる値の
交差が常に空になる。合流後の値は Source ごとの評価条件から全射に沿って降下させる。
増大項の複体同型では `unionIso` と同じく、セルの宇宙に有限添字の宇宙を含める。
添字の宇宙が大きい場合は、有限族を `Fintype.equivFin` で番号付けしてから適用する。
-/

open CategoryTheory
open SHIGURE.Diagnostic.Confluence

universe u v w z
noncomputable section
namespace SHIGURE.Diagnostic.Input

variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
    {W' : L → Type*} {E : ReadingData S L W'} {T : Type*} {ι : Type w}

section
variable {K : Cells.{z}} (P : Input D K T) (l : L) (a : ι → Set.range (D.value l))
    (Q : Input E K T) (c : Set.range (E.value l))

/-- 命題16.10 の多重合流。定義16.1 の全射を固定し、合流する実現値を
Source ごとに指定する条件 `h` から、合流後の値の逆像を求める。 -/
theorem valueRegion_eq_iUnion (hq : Q.q = P.q)
    (h : ∀ s, E.value l s = c.val ↔ ∃ i, D.value l s = (a i).val) :
    Q.valueRegion l c = ⋃ i, P.valueRegion l (a i) := by
  apply P.surj.preimage_injective
  rw [Set.preimage_iUnion]
  conv_lhs => lhs; rw [← hq]
  simp only [valueRegion, preimage_labelSet E.value Q.q Q.surj Q.sufficient,
    preimage_labelSet D.value P.q P.surj P.sufficient]
  ext s
  rw [Set.mem_iUnion]
  exact h s

/-- 命題16.10 の合流後のセル系。同じ全射と支持の上で式の値が `h` のように
合流すると、定義16.1 の可視ブロックは合流前の値の逆像の和集合から得られる。 -/
theorem visible_iUnion_eq_visible (hq : Q.q = P.q) (hs : Q.support = P.support)
    (h : ∀ s, E.value l s = c.val ↔ ∃ i, D.value l s = (a i).val) :
    P.support.visible P.mono (⋃ i, P.valueRegion l (a i)) = Q.visible ⟨l, c⟩ := by
  rw [← P.valueRegion_eq_iUnion l a Q c hq h, Input.visible]
  congr 1
  exact hs.symm

variable [Fintype ι]

/-- 命題16.10 の交差添字の判定。定義16.1 の十分な全射により、同じセルの
支持 `C` における可視性を、各実現値について独立に Source の存在へ戻す。 -/
theorem subset_blocks_valueRegion_iff (C : Set T) (J : Finset ι) :
    J ⊆ blocks (fun i => P.valueRegion l (a i)) C ↔
      ∀ i ∈ J, ∃ s, P.q s ∈ C ∧ D.value l s = (a i).val := by
  rw [Finset.subset_iff]
  exact forall_congr' fun i => forall_congr' fun _ =>
    (mem_blocks _ C i).trans (P.visible_iff ⟨l, a i⟩ C)

/-- 命題16.10 の非空な交差 `J` に現れるセル。定義16.1 のセル支持 `p` のもとで
各値を読む Source が存在するとき、交差次数 `J.card` にその座標が一つだけある。 -/
theorem existsUnique_occurrence_valueRegion_iff {X : Type*} (p : X → Set T) (x : X)
    (J : Finset ι) (hJ : J.Nonempty) :
    (∃! y : Occurrence p (fun i => P.valueRegion l (a i)) J.card,
      y.1 = x ∧ y.2.val = J) ↔
      ∀ i ∈ J, ∃ s, P.q s ∈ p x ∧ D.value l s = (a i).val := by
  rw [← P.subset_blocks_valueRegion_iff l a (p x) J]
  constructor
  · rintro ⟨y, ⟨rfl, hy⟩, _⟩
    intro i hi
    exact y.2.property.1 (by rw [hy]; exact hi)
  · intro h
    refine ⟨⟨x, J, h, rfl, hJ.mono h⟩, ⟨rfl, rfl⟩, ?_⟩
    exact fun y hy => occurrence_ext _ _ hy.1 hy.2

end

section
variable {K : Cells.{max w z}} (P : Input D K T) (l : L) (a : ι → Set.range (D.value l))
    (Q : Input E K T) (c : Set.range (E.value l))

/-- 命題16.10 の有限 Mayer–Vietoris 複体の増大項。固定した全射と支持の上で
実現値が `h` に従って合流すると、任意の交代符号用の全順序と定義16.1 の係数環で
合流後の可視ブロックとの複体同型を得る。 -/
def mayerVietorisZeroIso [Fintype ι] [LinearOrder ι] (Λ : Type*) [CommRing Λ]
    (hq : Q.q = P.q) (hs : Q.support = P.support)
    (h : ∀ s, E.value l s = c.val ↔ ∃ i, D.value l s = (a i).val) :
    (mayerVietoris P.support P.mono (fun i => P.valueRegion l (a i)) Λ).X 0 ≅
      (Q.visible ⟨l, c⟩).cochains Λ :=
  unionIso (fun i => P.valueRegion l (a i)) Λ P.support P.mono ≪≫
    eqToIso (congrArg (fun M : Cells => M.cochains Λ)
      (P.visible_iUnion_eq_visible l a Q c hq hs h))

end

/-- 命題16.10 の任意の有限族に対する増大項。定義16.1 のセルと独立の宇宙にある
添字を有限性から番号付けし、同じ合流条件 `h` で `mayerVietorisZeroIso` を使う。 -/
def mayerVietorisFinZeroIso {K : Cells.{z}} (P : Input D K T) (l : L) [Fintype ι]
    (a : ι → Set.range (D.value l)) (Q : Input E K T) (c : Set.range (E.value l))
    (Λ : Type*) [CommRing Λ] (hq : Q.q = P.q) (hs : Q.support = P.support)
    (h : ∀ s, E.value l s = c.val ↔ ∃ i, D.value l s = (a i).val) :
    (mayerVietoris P.support P.mono
      (fun j => P.valueRegion l (a ((Fintype.equivFin ι).symm j))) Λ).X 0 ≅
      (Q.visible ⟨l, c⟩).cochains Λ := by
  refine P.mayerVietorisZeroIso l (a ∘ (Fintype.equivFin ι).symm) Q c Λ hq hs ?_
  intro s
  rw [h]
  exact (Fintype.equivFin ι).symm.surjective.exists

end SHIGURE.Diagnostic.Input
