import Formal.SHIGURE.Part5.Geometry.RootTransition

/-!
# 付録D.2・定理16.9　根スキームの遷移射の恒等則と合成則

## Implementation notes

三重の重なり上で二つの経路を比較するため、引き戻しの両射影で遷移射を調べる。
重なりのアフィン性を仮定せず、アフィン表示への射についてだけ根代数の合成則を使う。
幾何点の集合だけを比較すると、重根の厚みを含むスキームの射の一致は判定できない。
-/

open CategoryTheory AlgebraicGeometry CommRingCat Polynomial

universe u
namespace SHIGURE.Diagnostic.RootFamily

variable {A A' A'' : Type u} [CommRing A] [CommRing A'] [CommRing A'']
  {B B' B'' : Scheme.{u}}

/-- 付録D.2 で一つの表示を自身と比較する際の `transition` の恒等則。
構成16.8 の多項式を含む任意の多項式に対し、係数の一致は `Polynomial.map_id` から従う。 -/
theorem transition_id (t : B ⟶ Spec (.of A)) (P : A[X]) :
    transition (t := t) (t' := t) (P := P) (P' := P) (RingHom.id A) (𝟙 B)
      (by rw [ofHom_id, Spec.map_id, Category.comp_id, Category.id_comp])
      (by rw [Polynomial.map_id]) = 𝟙 (scheme t P) := by
  apply (square t P).hom_ext
  · have hid : AdjoinRoot.map (RingHom.id A) P P (by rw [Polynomial.map_id]) =
        RingHom.id (AdjoinRoot P) := by
      ext <;> simp
    rw [transition_model, hid, ofHom_id, Spec.map_id, Category.comp_id, Category.id_comp]
  · rw [transition_display, Category.comp_id, Category.id_comp]

/-- 付録D.2 の三重の重なりで用いる `transition` の合成則。
定理16.9 の基底変更と係数表示の両立を `w`, `w'` で、同じ読み出しから得られる
根の多項式の一致を `m`, `m'` で表す。合成後の一致は `Polynomial.map_map` から従う。 -/
theorem transition_comp
    {t : B ⟶ Spec (.of A)} {t' : B' ⟶ Spec (.of A')} {t'' : B'' ⟶ Spec (.of A'')}
    {P : A[X]} {P' : A'[X]} {P'' : A''[X]}
    (b : A →+* A') (g : B' ⟶ B) (w : t' ≫ Spec.map (ofHom b) = g ≫ t) (m : P.map b = P')
    (c : A' →+* A'') (g' : B'' ⟶ B') (w' : t'' ≫ Spec.map (ofHom c) = g' ≫ t')
    (m' : P'.map c = P'') :
    transition c g' w' m' ≫ transition b g w m =
      transition (c.comp b) (g' ≫ g)
        (by rw [ofHom_comp, Spec.map_comp, ← Category.assoc, w', Category.assoc, w,
          Category.assoc])
        (by rw [← Polynomial.map_map, m, m']) := by
  apply (square t P).hom_ext
  · rw [Category.assoc, transition_model, ← Category.assoc, transition_model, Category.assoc,
      ← Spec.map_comp, ← ofHom_comp, AdjoinRoot.map_comp_map, transition_model]
  · rw [Category.assoc, transition_display, ← Category.assoc, transition_display,
      Category.assoc, transition_display]

end SHIGURE.Diagnostic.RootFamily
