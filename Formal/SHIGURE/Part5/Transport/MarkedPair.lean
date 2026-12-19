import Formal.SHIGURE.Part5.Transport.MarkedGroupExample

/-!
# 例15.9　二点が残る冪等射と像の交換

## Implementation notes

三点集合の 1 と 2 を同じ代表に送る。像の交換を Karoubi 圏の台写像として定めると、逆との合成は元の冪等射になる。
-/

open CategoryTheory CategoryTheory.Idempotents

universe v u
noncomputable section
namespace SHIGURE.Transport.Normalization
namespace Marked.Triple

/-- 例15.9 第二例の端点。 -/
def pair : Marked (Type) := ⟨⟨Fin 3, ![0,1,1], funext (by decide)⟩⟩

/-- 例15.9 第二例の恒等比較。 -/
def second : Marked.Comparison (Type) := Arrow.mk (𝟙 pair)

/-- 例15.9 の像の二点を交換する射。 -/
def flip : pair.point ⟶ pair.point :=
  ⟨show Fin 3 → Fin 3 from ![1,0,0], funext (show ∀ i : Fin 3,
    (show Fin 3 → Fin 3 from pair.point.p) ((![1,0,0] : Fin 3 → Fin 3)
      ((show Fin 3 → Fin 3 from pair.point.p) i)) = (![1,0,0] : Fin 3 → Fin 3) i by decide)⟩

/-- 例15.9 の像の交換の二乗は Karoubi 圏での恒等射。 -/
theorem flip_twice : flip ≫ flip = 𝟙 pair.point := by
  apply Karoubi.hom_ext
  change (fun i : Fin 3 => (show Fin 3 → Fin 3 from flip.f)
    ((show Fin 3 → Fin 3 from flip.f) i)) = (show Fin 3 → Fin 3 from pair.point.p)
  exact funext (by decide)

/-- 例15.9 の像にある自己同型。 -/
def exchange : Aut pair.point := ⟨flip, flip, flip_twice, flip_twice⟩

/-- 例15.9 の交換と恒等の区別。 -/
theorem exchange_ne : exchange ≠ 1 := fun h =>
  (by decide : (1 : Fin 3) ≠ 0)
    (congrArg (fun a : Aut pair.point => (show Fin 3 → Fin 3 from a.hom.f) 0) h)

/-- 例15.9 の恒等比較は像の恒等比較に写る。 -/
theorem second_id : compress second.hom = 𝟙 pair.point := (observe (Type)).map_id pair

/-- 例15.9 の像では両端を同時に交換できる。 -/
theorem exchange_mem : (exchange, exchange) ∈ observed second := by
  rw [mem_observed, second_id]
  change flip ≫ 𝟙 pair.point = 𝟙 pair.point ≫ flip
  rw [Category.id_comp, Category.comp_id]

/-- 例15.9 の像で片端だけ交換することはできない。 -/
theorem exchange_left : (exchange, 1) ∉ observed second := by
  rw [mem_observed, second_id]
  change flip ≫ 𝟙 pair.point ≠ 𝟙 pair.point ≫ 𝟙 pair.point
  rw [Category.comp_id, Category.id_comp]
  exact fun h => exchange_ne (Iso.ext h)

end Marked.Triple

end SHIGURE.Transport.Normalization
