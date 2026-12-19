import Formal.SHIGURE.Part5.Diagnostics.ConfluenceIndex

/-!
# 命題16.10　増大項と合流後の可視セル系

## Implementation notes

交差次数 0 の添字は空集合と、可視ブロックが少なくとも一つ存在することの証明である。
見えるブロックごとに数えると重なりのセルが重複するので、添字から元のセルだけを取り出す。
逆向きには空集合を添える。いずれもセル名を保存するため、定義16.1 の微分と可換する。
関数の線形同型と微分の式は添字とセルの宇宙を独立に取る。複体同型では二つの
`ModuleCat` の宇宙をそろえるため、セルの宇宙に添字の宇宙を含める。
-/

open CategoryTheory Finset

universe u v r
noncomputable section
namespace SHIGURE.Diagnostic.Confluence

variable {ι : Type u} [Fintype ι] {T X Y : Type*} (A : ι → Set T) (p : X → Set T)

/-- 命題16.10 の増大項の可視性。定義16.1 のセル支持 `s` がいずれかの
合流ブロックで見えることは、和集合で見えることと同値である。 -/
theorem blocks_nonempty_iff (s : Set T) :
    (blocks A s).Nonempty ↔ ∃ t ∈ s, t ∈ ⋃ i, A i := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨t, ht, ha⟩ := (mem_blocks A s i).mp hi
    exact ⟨t, ht, Set.mem_iUnion.mpr ⟨i, ha⟩⟩
  · rintro ⟨t, ht, hu⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
    exact ⟨i, (mem_blocks A s i).mpr ⟨t, ht, hi⟩⟩

/-- 命題16.10 の交差次数 0 の出現と、定義16.1 の支持 `p` で
合流後に見えるセルの同値。空添字の一意性がセルごとの重複を除く。 -/
def unionEquiv :
    Occurrence p A 0 ≃ {x // ∃ t ∈ p x, t ∈ ⋃ i, A i} where
  toFun x := ⟨x.1, (blocks_nonempty_iff A (p x.1)).mp x.2.property.2.2⟩
  invFun x := ⟨x.val, ∅, empty_subset _, card_empty, (blocks_nonempty_iff A _).mpr x.property⟩
  left_inv x := occurrence_ext A 0 rfl (card_eq_zero.mp x.2.property.2.1).symm
  right_inv _ := Subtype.ext rfl

/-- 命題16.10 の `unionEquiv` の順方向では、定義16.1 のセル名を保つ。 -/
theorem unionEquiv_val (x : Occurrence p A 0) : (unionEquiv A p x).val = x.1 := rfl

/-- 命題16.10 の `unionEquiv` の逆方向では、和集合の各セルに空添字を付ける。 -/
theorem unionEquiv_symm_val (x : {x // ∃ t ∈ p x, t ∈ ⋃ i, A i}) :
    ((unionEquiv A p).symm x).1 = x.val ∧ ((unionEquiv A p).symm x).2.val = ∅ :=
  ⟨rfl, rfl⟩

/-- 命題16.10 の増大項で下位セルに移る操作。定義16.1 の支持包含 `e` により、
上位セルの可視性を与えた点を下位セルでもそのまま使える。 -/
theorem unionEquiv_descend {q : Y → Set T} (f : X → Y) (e : ∀ x, p x ⊆ q (f x))
    (x : Occurrence p A 0) :
    unionEquiv A q (descend A 0 f e x) =
      Subtype.map f (fun y hy => by
        obtain ⟨t, ht, ha⟩ := hy
        exact ⟨t, e y ht, ha⟩) (unionEquiv A p x) :=
  Subtype.ext rfl

variable (Λ : Type r) [CommRing Λ]

/-- 命題16.10 の和集合のコチェインを増大項に移す線形同型。
定義16.1 の係数環上でセル名を保つ `unionEquiv` に沿って引き戻す。 -/
def unionCoords :
    ({x // ∃ t ∈ p x, t ∈ ⋃ i, A i} → Λ) ≃ₗ[Λ] (Occurrence p A 0 → Λ) :=
  LinearEquiv.funCongrLeft Λ Λ (unionEquiv A p)

/-- 命題16.10 の `unionCoords` は和集合の同じセルでの関数値を読む。 -/
theorem unionCoords_apply (z : {x // ∃ t ∈ p x, t ∈ ⋃ i, A i} → Λ)
    (x : Occurrence p A 0) : unionCoords A p Λ z x = z (unionEquiv A p x) := rfl

section
variable {K : Cells.{v}} (U : Support K T) (h : U.FaceMono)

/-- 命題16.10 の増大項と和集合の端点差の一致。定義16.1 の支持包含を
両端に適用し、元のセル名を保って引き戻す。 -/
theorem d0_unionCoords (z : (U.visible h (⋃ i, A i)).V → Λ) :
    (intersections U h A 0).d0 Λ (unionCoords A U.v Λ z) =
      unionCoords A U.e Λ ((U.visible h (⋃ i, A i)).d0 Λ z) := by
  funext x
  rw [unionCoords_apply, Cells.d0_apply, Cells.d0_apply]
  rfl

/-- 命題16.10 の増大項と和集合の三辺の交代和の一致。定義16.1 の支持包含に
より、各辺の出現を元の順序で保つ。 -/
theorem d1_unionCoords (z : (U.visible h (⋃ i, A i)).E → Λ) :
    (intersections U h A 0).d1 Λ (unionCoords A U.e Λ z) =
      unionCoords A U.f Λ ((U.visible h (⋃ i, A i)).d1 Λ z) := by
  funext x
  rw [unionCoords_apply, Cells.d1_apply, Cells.d1_apply]
  rfl
end

variable {K : Cells.{max u v}} (U : Support K T) (h : U.FaceMono)

/-- 命題16.10 の増大項は合流後の可視ブロックの複体である。
定義16.1 の支持包含と係数環を用いて、三つの次数で `unionCoords` を同時に適用する。 -/
def unionIso :
    (intersections U h A 0).cochains Λ ≅ (U.visible h (⋃ i, A i)).cochains Λ :=
  (Three.functor.mapIso (ShortComplex.isoMk
    (S₁ := (U.visible h (⋃ i, A i)).short Λ) (S₂ := (intersections U h A 0).short Λ)
    (unionCoords A U.v Λ).toModuleIso (unionCoords A U.e Λ).toModuleIso
    (unionCoords A U.f Λ).toModuleIso
    (ModuleCat.hom_ext (LinearMap.ext (d0_unionCoords A Λ U h)))
    (ModuleCat.hom_ext (LinearMap.ext (d1_unionCoords A Λ U h))))).symm

/-- 命題16.10 の増大に使う `unionIso` の逆射。定義16.1 の頂点関数を移す。 -/
theorem unionIso_inv_f_zero (z : (U.visible h (⋃ i, A i)).V → Λ) :
    (unionIso A Λ U h).inv.f 0 z = unionCoords A U.v Λ z := rfl

/-- 命題16.10 の増大に使う `unionIso` の逆射。定義16.1 の辺関数を移す。 -/
theorem unionIso_inv_f_one (z : (U.visible h (⋃ i, A i)).E → Λ) :
    (unionIso A Λ U h).inv.f 1 z = unionCoords A U.e Λ z := rfl

/-- 命題16.10 の増大に使う `unionIso` の逆射。定義16.1 の面関数を移す。 -/
theorem unionIso_inv_f_two (z : (U.visible h (⋃ i, A i)).F → Λ) :
    (unionIso A Λ U h).inv.f 2 z = unionCoords A U.f Λ z := rfl

end SHIGURE.Diagnostic.Confluence
