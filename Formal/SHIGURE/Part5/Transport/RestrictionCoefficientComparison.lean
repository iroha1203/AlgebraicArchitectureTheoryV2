import Formal.SHIGURE.Part5.Transport.RestrictionCoefficient
import Formal.SHIGURE.Part5.Transport.ConstraintNormalLabel

/-!
# 構成14.10c　全比較に作用する係数変更の可換正方形

## Implementation notes

設定14.9(4) の単位と合成を、翻訳の異なる比較も含めて検査する。
第8章の正規形の係数変更関手は意味図式から比較を引き戻して定まるので、
その射を `normalLabel_change` で全ての行列と翻訳に戻し、
`normalLabel_injective` で関手の厳密な等式を得る。
-/

open CategoryTheory SHIGURE.ConstrainedChanges

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Restriction

variable {k R S T U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  {D : Input k} {i j : D.Index}

/-- 構成14.10c の恒等環射は全比較の翻訳と一般線形群の元を保つ。 -/
theorem labelMap_id (f : Label D R i j) : f.map (RingHom.id R) = f := by
  apply Label.ext
  · rfl
  funext v s
  apply Units.ext
  rfl

/-- 構成14.10c の比較行列と逆行列を一つの単元として係数変更する合成則。 -/
theorem labelMap_comp (b : R →+* S) (c : S →+* U) (f : Label D R i j) :
    (f.map b).map c = f.map (c.comp b) := by
  apply Label.ext
  · rfl
  funext v s
  apply Units.ext
  rfl

/-- 定義8.5 の翻訳を逆にして逆行列を取る操作と、構成14.10c の係数変更の可換式。 -/
theorem labelMap_symm (b : R →+* S) (f : Label D R i j) :
    f.symm.map b = (f.map b).symm := by
  have h := Label.map_trans b f f.symm
  rw [Label.trans_symm, Label.map_identity] at h
  calc
    f.symm.map b = ((f.map b).symm.trans (f.map b)).trans (f.symm.map b) := by
      rw [Label.symm_trans, Label.identity_trans]
    _ = (f.map b).symm := by rw [Label.trans_assoc, ← h, Label.trans_identity]

variable [Algebra k R] [Algebra k S] [Algebra k T] [Algebra k U]

/-- 設定14.9(4) の係数正方形を、全生記録間の翻訳と可逆行列に作用させる。 -/
theorem labelMap_square {b : R →ₐ[k] S} {c : S →ₐ[k] U} {a : R →ₐ[k] T} {d : T →ₐ[k] U}
    (e : c.comp b = d.comp a) (f : Label D R i j) :
    (f.map b.toRingHom).map c.toRingHom = (f.map a.toRingHom).map d.toRingHom := by
  rw [labelMap_comp, labelMap_comp]
  exact congrArg (fun h : R →ₐ[k] U => f.map h.toRingHom) e

variable (D)

/-- `send` の射の照合用補題。両端の等式に沿って比較を同じ型に戻す。 -/
theorem comparison_heq {x x' y y' : Record D R} (hx : x = x') (hy : y = y')
    {f : x ⟶ y} {g : x' ⟶ y'} (h : HEq (normalLabel D f) (normalLabel D g)) : HEq f g := by
  subst x' y'
  exact heq_of_eq (normalLabel_injective D (eq_of_heq h))

/-- 設定14.9(4) の単位。第8章の正規形の比較を含む関手全体の等式。 -/
theorem send_id : send D (AlgHom.id k R) = 𝟭 (Record D R) := by
  have obj (x : Record D R) : (send D (AlgHom.id k R)).obj x = x :=
    congrArg (fun f => f.onData none x) (change_id (R := R) D)
  refine Functor.hext obj ?_
  intro x y f
  apply comparison_heq D (obj x) (obj y)
  exact heq_of_eq ((normalLabel_change D (AlgHom.id k R) f).trans (labelMap_id _))

/-- 設定14.9(4) の合成。任意の翻訳間の射を含めて、合成係数射の作用と一致する。 -/
theorem send_comp (b : R →ₐ[k] S) (c : S →ₐ[k] U) :
    send D b ⋙ send D c = send D (c.comp b) := by
  have obj (x : Record D R) :
      (send D c).obj ((send D b).obj x) = (send D (c.comp b)).obj x :=
    congrArg (fun f => f.onData none x) (change_comp D b c)
  refine Functor.hext obj ?_
  intro x y f
  apply comparison_heq D (obj x) (obj y)
  have h := normalLabel_change D c ((comparisons D b).send f)
  rw [normalLabel_change D b f, labelMap_comp] at h
  exact heq_of_eq (h.trans (normalLabel_change D (c.comp b) f).symm)

variable {b : R →ₐ[k] S} {c : S →ₐ[k] U} {a : R →ₐ[k] T} {d : T →ₐ[k] U}
  (e : c.comp b = d.comp a)
include e

/-- 設定14.9(4) の係数正方形。正規形上では関手として厳密に可換である。 -/
theorem send_square : send D b ⋙ send D c = send D a ⋙ send D d := by
  rw [send_comp, send_comp, e]

/-- 設定14.9(4) の全比較の可換式。各端で使う同定は型写像の等式そのものである。 -/
theorem comparison_square {x y : Record D R} (f : x ⟶ y) :
    (comparisons D c).send ((comparisons D b).send f) ≫
        eqToHom (C := Record D U) ((change_square D e).data none y) =
      eqToHom (C := Record D U) ((change_square D e).data none x) ≫
        (comparisons D d).send ((comparisons D a).send f) := by
  have h := send_square D e
  change (send D b ⋙ send D c).map f ≫ eqToHom (Functor.congr_obj h y) =
    eqToHom (Functor.congr_obj h x) ≫ (send D a ⋙ send D d).map f
  rw [Functor.congr_hom h, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

end SHIGURE.Transport.Constraint.Restriction
