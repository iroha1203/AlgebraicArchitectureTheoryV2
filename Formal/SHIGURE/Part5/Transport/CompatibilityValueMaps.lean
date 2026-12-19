import Formal.SHIGURE.Part5.Transport.ConstraintValues

/-!
# 設定14.9(4)　値写像と値条件の係数変更

## Implementation notes

構成14.10c では原始値と最終値に同じ成分作用を使う。係数正方形では
両経路の合成の一致だけを仮定する。値条件の部分型にも写像を作り、
各点での等式を示すので、環射による単元の反映や単射性を使わずに済む。
-/

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Compatibility

variable {k R S T U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    {n m : ℕ}

/-- 設定14.9(4) の値写像の単位。合成は任意の長さの組に対する `values_comp` である。 -/
theorem values_id (x : Fin m → R) : values (RingHom.id R) x = x := rfl

variable [Algebra k R] [Algebra k S] [Algebra k T] [Algebra k U] (V : Region k m)

/-- 構成14.10c の零条件と単元条件の保存により、最終値の写像を部分関手に制限する。 -/
def regionMap (b : R →ₐ[k] S) (x : V.locus R) : V.locus S :=
  ⟨values b.toRingHom x.val, V.maps b x.property⟩

/-- 設定14.9(3) の値条件の包含と `regionMap` の自然性。 -/
theorem regionMap_val (b : R →ₐ[k] S) (x : V.locus R) :
    (regionMap V b x).val = values b.toRingHom x.val := rfl

/-- 設定14.9(4) の単位を条件付きの値に制限しても各点は変わらない。 -/
theorem regionMap_id (x : V.locus R) : regionMap V (AlgHom.id k R) x = x :=
  Subtype.ext (values_id x.val)

/-- 設定14.9(4) の二つの係数変更の合成は値条件の部分型で厳密に一致する。 -/
theorem regionMap_comp (b : R →ₐ[k] S) (c : S →ₐ[k] U) (x : V.locus R) :
    regionMap V c (regionMap V b x) = regionMap V (c.comp b) x :=
  Subtype.ext (values_comp b.toRingHom c.toRingHom x.val)

variable {b : R →ₐ[k] S} {c : S →ₐ[k] U} {a : R →ₐ[k] T} {d : T →ₐ[k] U}
    (e : c.comp b = d.comp a)
include e

/-- 設定14.9(4) の各原始値の写像の正方形。原始式の実現値に限らず全ての元で成り立つ。 -/
theorem scalar_square (x : R) : c (b x) = d (a x) :=
  congrArg (fun f : R →ₐ[k] U => f x) e

/-- 設定14.9(4) の原始値の組と最終値の組の両方に適用する係数正方形。 -/
theorem values_square (x : Fin m → R) :
    values c.toRingHom (values b.toRingHom x) = values d.toRingHom (values a.toRingHom x) :=
  funext fun j => scalar_square e (x j)

/-- 構成14.10c の演算と係数正方形。第一経路で原始値を運んでから評価し、
第二経路で最終値を運んだ場合と比較する。 -/
theorem evaluate_square (p : Fin m → MvPolynomial (Fin n) k) (x : Fin n → R) :
    evaluate p (values c.toRingHom (values b.toRingHom x)) =
      values d.toRingHom (values a.toRingHom (evaluate p x)) := by
  rw [evaluate_map, evaluate_map, values_square e]

/-- 設定14.9(4) の係数正方形を、構成14.10c の値条件を満たす値の上で読む。 -/
theorem regionMap_square (x : V.locus R) :
    regionMap V c (regionMap V b x) = regionMap V d (regionMap V a x) :=
  Subtype.ext (values_square e x.val)

end SHIGURE.Transport.Constraint.Compatibility
