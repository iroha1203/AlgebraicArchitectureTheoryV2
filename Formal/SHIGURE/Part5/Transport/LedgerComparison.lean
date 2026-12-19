import Formal.SHIGURE.Part5.Transport.LedgerSquare
import Formal.SHIGURE.Part5.Transport.LedgerWords

/-!
# 例14.8　意味射・語・公開量の比較

## Implementation notes

第7章の語の状態写像を、read と恒等を持つ系での意味射と同定する。
正方形の左右の射を明示し、係数を続けて動かしても同じ正方形になることを示す。
-/

open CategoryTheory SHIGURE.SemanticChanges SHIGURE.SemanticChanges.Ledger
universe u
namespace SHIGURE.Transport.Account

variable {R : Type u} [CommRing R]

/-- 単一台帳への射影は第7章の語に沿う状態写像である。 -/
theorem projection_apply (x : R × R) :
    (projection R).left x = (Ledger.projection R 1 (-1)).mapState .state x := rfl

/-- 内部表示をまとめる意味射と語の状態写像が一致する。 -/
theorem change_state (x : R × R) :
    (change R).left x = (collectMap R).mapState .state x := rfl

/-- 状態射の合成は単一台帳の read の値を保つ。 -/
theorem projection_read (x : R × R) :
    (singleObject R).hom ((projection R).left x) = (splitObject R).hom x := rfl

/-- 単一台帳の apply を保つ。 -/
theorem projection_apply_op (x : R × R) (a : R) :
    (projection R).left (deposit x a) = (show R from (projection R).left x) + a := read_deposit x a

variable {S T : Type u} [CommRing S] [CommRing T] (b : R →+* S)

/-- 分割台帳の係数変更の成分表示。 -/
theorem square_left (x : R × R) : (square b).left x = (b x.1,b x.2) := rfl

/-- 公開量の係数変更の成分表示。 -/
theorem square_right (x : R) : (square b).right x = b x := rfl

/-- 内部表示の変更と係数比較が状態写像として可換。 -/
theorem change_square :
    (change R).left ≫ (square b).left = (square b).left ≫ (change S).left :=
  funext (compare_collect b)

/-- 二段の係数変更の可換正方形は一段の変更の正方形になる。 -/
theorem square_comp (c : S →+* T) : square b ≫ square c = square (c.comp b) :=
  Arrow.hom_ext _ _ rfl rfl

/-- 恒等の係数変更は両側とも恒等射を与える。 -/
theorem square_id : square (RingHom.id R) = 𝟙 _ :=
  Arrow.hom_ext _ _ rfl rfl

end SHIGURE.Transport.Account
