import Formal.SHIGURE.Part1.LensFixed

/-!
# 例14.7　lens の view 制限

## Implementation notes

固定 view のファイバーは、指定された型との等式を保持する。
読み書きの前後でその等式を使い、状態は埋め込みの像の逆像に取る。
空の view にも適用するため、像の外で逆関数を選ばない。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.View

variable {V W : Type u} (j : W ↪ V) (L : Lens.Fixed V)

/-- 固定した view の型で値を読む。 -/
def read (s : L.val.State) : V := cast L.property (L.val.get s)

/-- 固定した view の型で値を書き込む。 -/
def write (s : L.val.State) (v : V) := L.val.put s (cast L.property.symm v)

/-- 現在値を書き戻すと状態は変わらない。 -/
theorem write_read (s : L.val.State) : write L s (read L s) = s := by
  simp only [write,read,cast_cast,cast_eq,L.val.put_get]

/-- 書き込んだ値が読める。 -/
theorem read_write (s : L.val.State) (v : V) : read L (write L s v) = v := by
  simp only [write,read,L.val.get_put,cast_cast,cast_eq]

/-- 最後の値だけが残る。 -/
theorem write_write (s : L.val.State) (v w : V) :
    write L (write L s v) w = write L s w := L.val.put_put _ _ _

/-- 埋め込みの像に対応する状態。 -/
abbrev States := {s : L.val.State // read L s ∈ Set.range j}

/-- 制限後の読み取り。 -/
def get (s : States j L) : W := Classical.choose s.property

/-- 像に戻せば元の読み取りを得る。 -/
theorem get_spec (s : States j L) : j (get j L s) = read L s.val :=
  Classical.choose_spec s.property

/-- 制限後の書き込み。 -/
def put (s : States j L) (w : W) : States j L :=
  ⟨write L s.val (j w),w,(read_write L _ _).symm⟩

/-- 制限した view での GetPut。 -/
theorem put_get (s : States j L) : put j L s (get j L s) = s := by
  apply Subtype.ext
  change write L s.val (j (get j L s)) = s.val
  rw [get_spec,write_read]

/-- 制限した view での PutGet。 -/
theorem get_put (s : States j L) (w : W) : get j L (put j L s w) = w :=
  j.injective ((get_spec j L _).trans (read_write L s.val (j w)))

/-- 制限した view での PutPut。 -/
theorem put_put (s : States j L) (v w : W) : put j L (put j L s v) w = put j L s w :=
  Subtype.ext (write_write L s.val (j v) (j w))

/-- 例14.7 の制限された lens を固定 view のファイバーに入れる。 -/
def restrict : Lens.Fixed W :=
  ⟨Lens.ofTypes (States j L) W (get j L) (put j L)
    (put_get j L) (get_put j L) (put_put j L),rfl⟩

end SHIGURE.Transport.View
