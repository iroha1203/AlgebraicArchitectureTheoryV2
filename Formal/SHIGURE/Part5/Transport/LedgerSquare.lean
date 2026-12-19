import Formal.SHIGURE.Part5.Transport.LedgerOperations
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# 例14.8　分割台帳の意味射と係数変更

## Implementation notes

read と恒等だけの系では、状態の型から固定公開量への写像と
その上の可換三角形で対象と射が尽くされるため、Over を使う。
係数を変える正方形は公開量も動くので射の圏 Arrow に取る。
-/

open CategoryTheory SHIGURE.SemanticChanges SHIGURE.SemanticChanges.Ledger
universe u
namespace SHIGURE.Transport.Account

variable {R : Type u} [CommRing R]

/-- 固定した公開量への read を持つ台帳。 -/
def splitObject (R : Type u) [CommRing R] : Over R := Over.mk (show R × R ⟶ R from splitRead R)

/-- 公開量だけを持つ単一台帳。 -/
def singleObject (R : Type u) : Over R := Over.mk (𝟙 R)

/-- 公開量を保つ単一台帳への状態射。 -/
def projection (R : Type u) [CommRing R] : splitObject R ⟶ singleObject R :=
  Over.homMk (splitRead R) (Category.comp_id _)

/-- 公開量の上での内部表示の変更。 -/
def change (R : Type u) [CommRing R] : splitObject R ⟶ splitObject R :=
  Over.homMk (collect (R := R)) (funext (read_collect (R := R)))

/-- 内部表示の変更の状態写像。 -/
theorem change_apply (x : R × R) : (change R).left x = collect x := rfl

/-- この意味射を二度適用しても同じ意味射になる。 -/
theorem change_twice : change R ≫ change R = change R :=
  Over.OverMorphism.ext (funext (idempotent (R := R)))

/-- 内部表示を先に変えても状態の射影は変わらない。 -/
theorem change_project : change R ≫ projection R = projection R :=
  Over.OverMorphism.ext (funext (read_collect (R := R)))

/-- 係数を動かす場合の二成分の比較。 -/
def compare {S : Type u} [CommRing S] (b : R →+* S) (x : R × R) := (b x.1,b x.2)

variable {S : Type u} [CommRing S] (b : R →+* S)

/-- 状態比較と公開量の比較は可換。 -/
theorem read_compare (x : R × R) :
    splitRead S (compare b x) = b (splitRead R x) := (map_add b _ _).symm

/-- 分割台帳の射影に関する係数変更の可換正方形。 -/
def square : Arrow.mk (projection R).left ⟶ Arrow.mk (projection S).left :=
  Arrow.homMk (compare b) (fun x => b x) (funext (read_compare b))

/-- 係数と内部表示の順序は交換できる。 -/
theorem compare_collect (x : R × R) :
    compare b (collect x) = collect (compare b x) :=
  Prod.ext (read_compare b x).symm (map_zero b)

/-- 入金のパラメータも環射で送る。 -/
theorem compare_deposit (x : R × R) (a : R) :
    compare b (deposit x a) = deposit (compare b x) (b a) :=
  Prod.ext (map_add b x.1 a) rfl

/-- 振り替えのパラメータも環射で送る。 -/
theorem compare_transfer (x : R × R) (t : R) :
    compare b (transfer x t) = transfer (compare b x) (b t) :=
  Prod.ext (map_sub b x.1 t) (map_add b x.2 t)

end SHIGURE.Transport.Account
