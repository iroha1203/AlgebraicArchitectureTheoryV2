import Formal.SHIGURE.Part5.Numbering.NumberEtale

/-!
# 例D.10　平方根の根スキームの Laurent 表示と連結性

## Implementation notes

基底の k[t,t⁻¹] と被覆の k[z,z⁻¹] は同じ型を使う。恒等写像による既定の代数構造と
競合しないように、t を z² に送る環準同型を明示し、根代数との環同型がこの写像を
誘導することを示す。逆写像は根の可逆性だけで定義できるため、標数 2 にも適用できる。
-/

open CategoryTheory AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

open Polynomial CommRingCat SHIGURE.FiniteRoot
variable (k : Type u) [Field k]

/-- 例D.10 の体 k 上で、被覆の座標の平方を基底の座標に代入する。 -/
def laurentSquare : LaurentPolynomial k →+* LaurentPolynomial k :=
  LaurentPolynomial.eval₂ LaurentPolynomial.C ((parameter_unit k).unit ^ 2)

/-- 例D.10 の構造射が体 k の定数を保つことを確認する。 -/
theorem laurentSquare_C (a : k) :
    laurentSquare k (LaurentPolynomial.C a) = LaurentPolynomial.C a :=
  LaurentPolynomial.eval₂_C _ _ _

/-- 例D.10 の構造射の座標式。代入に必要な可逆性は `parameter_unit` で得る。 -/
theorem laurentSquare_parameter : laurentSquare k (parameter k) = parameter k ^ 2 := by
  rw [laurentSquare, LaurentPolynomial.eval₂_T, zpow_one,
    Units.val_pow_eq_pow_val, IsUnit.unit_spec]

/-- 例D.10 の Laurent 環からの二射を定数と座標で比較する補題。
根代数への合成と Laurent 環への合成に同じ局所化の一意性を使う。 -/
private theorem laurent_ext {B : Type u} [CommRing B] {f g : LaurentPolynomial k →+* B}
    (hc : ∀ a : k, f (LaurentPolynomial.C a) = g (LaurentPolynomial.C a))
    (ht : f (parameter k) = g (parameter k)) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : k[X]))
  apply Polynomial.ringHom_ext
  · intro a
    change f (toLaurent (C a)) = g (toLaurent (C a))
    rw [toLaurent_C, hc]
  · change f (toLaurent X) = g (toLaurent X)
    rw [toLaurent_X]
    exact ht

/-- 例D.10 の逆写像の構成。体 k 上で普遍根の平方が単元なので、座標を根に送れる。 -/
private def fromLaurent : LaurentPolynomial k →+* AdjoinRoot (radical (parameter k)) :=
  LaurentPolynomial.eval₂ ((AdjoinRoot.of _).comp LaurentPolynomial.C)
    (radical_root_unit _ (parameter_unit k)).unit

/-- 例D.10 の逆写像の座標式。普遍根の可逆性は `fromLaurent` で解消済み。 -/
private theorem fromLaurent_parameter :
    fromLaurent k (parameter k) = AdjoinRoot.root (radical (parameter k)) := by
  rw [fromLaurent, LaurentPolynomial.eval₂_T, zpow_one, IsUnit.unit_spec]

/-- 例D.10 の体 k 上で、被覆の座標が平方の代入後に多項式を消す。 -/
private theorem laurent_eval :
    (radical (parameter k)).eval₂ (laurentSquare k) (parameter k) = 0 :=
  (radical_eval₂ _ _ _).mpr (laurentSquare_parameter k).symm

/-- 例D.10 の根代数を体 k 上の Laurent 多項式環と同定する主構成。
両向きの合成を生成元で検査し、逆写像の存在を導く。 -/
def radicalLaurentEquiv : AdjoinRoot (radical (parameter k)) ≃+* LaurentPolynomial k := by
  refine RingEquiv.ofRingHom (AdjoinRoot.lift (laurentSquare k) (parameter k)
    (laurent_eval k)) (fromLaurent k) ?_ ?_
  · apply laurent_ext
    · intro a
      rw [RingHom.comp_apply, fromLaurent, LaurentPolynomial.eval₂_C, RingHom.comp_apply,
        AdjoinRoot.lift_of, laurentSquare_C, RingHom.id_apply]
    · rw [RingHom.comp_apply, fromLaurent_parameter, AdjoinRoot.lift_root, RingHom.id_apply]
  · apply AdjoinRoot.ringHom_ext
    · rw [RingHom.comp_assoc, AdjoinRoot.lift_comp_of, RingHom.id_comp]
      apply laurent_ext
      · intro a
        rw [RingHom.comp_apply, laurentSquare_C, fromLaurent, LaurentPolynomial.eval₂_C,
          RingHom.comp_apply]
      · rw [RingHom.comp_apply, laurentSquare_parameter, map_pow, fromLaurent_parameter,
          radical_root_sq]
    · rw [RingHom.comp_apply, AdjoinRoot.lift_root, fromLaurent_parameter, RingHom.id_apply]

/-- 例D.10 の環同型で普遍根は被覆の座標 z に対応する。 -/
theorem radicalLaurentEquiv_root :
    radicalLaurentEquiv k (AdjoinRoot.root (radical (parameter k))) = parameter k :=
  AdjoinRoot.lift_root (laurent_eval k)

/-- 例D.10 の体 k 上の環同型を基底の Laurent 環に制限すると平方の代入を得る。 -/
theorem radicalLaurentEquiv_comp_of :
    (radicalLaurentEquiv k).toRingHom.comp (AdjoinRoot.of (radical (parameter k))) =
      laurentSquare k :=
  AdjoinRoot.lift_comp_of (laurent_eval k)

/-- 例D.10 の Laurent 表示。体 k 上の根代数の同型に Spec を適用する。 -/
def radicalLaurentIso :
    Spec (.of (LaurentPolynomial k)) ≅ Spec (.of (AdjoinRoot (radical (parameter k)))) :=
  Scheme.Spec.mapIso (radicalLaurentEquiv k).toCommRingCatIso.op

/-- 例D.10 の根スキームの同定。補題D.6 の構造射が t ↦ z² を誘導する。 -/
theorem radicalLaurentIso_projection :
    (radicalLaurentIso k).hom ≫ projection (radical (parameter k)) =
      Spec.map (ofHom (laurentSquare k)) := by
  change Spec.map (ofHom (radicalLaurentEquiv k).toRingHom) ≫ _ = _
  rw [projection, ← Spec.map_comp, ← ofHom_comp, radicalLaurentEquiv_comp_of]

/-- 例D.10 の根スキームの連結性。体 k 上の Laurent 環の整域性を同型で移す。 -/
theorem connectedSpace_radical :
    ConnectedSpace (Spec (.of (AdjoinRoot (radical (parameter k))))) := by
  letI : IsDomain (AdjoinRoot (radical (parameter k))) :=
    (radicalLaurentEquiv k).toMulEquiv.isDomain _
  infer_instance

end SHIGURE.Diagnostic.Numbering
