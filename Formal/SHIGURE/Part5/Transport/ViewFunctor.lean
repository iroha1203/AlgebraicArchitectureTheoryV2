import Formal.SHIGURE.Part5.Transport.ViewRestriction

/-!
# 例14.7　固定 view の間の制限関手

## Implementation notes

第2章の固定 view の射が持つ同一視を使う。状態写像の制限は
読み取りを保ち、更新を保つ式も元の状態で検査できる。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.View

variable {V W : Type u} (j : W ↪ V) {L M : Lens.Fixed V} (f : L ⟶ M)

/-- 固定 view の射は読み取りを保存する。 -/
theorem read_map (s : L.val.State) : read M (f.val.state s) = read L s := by
  rw [read,f.val.get_comm,(Lens.Fixed.view_lift_iff (A := L) (B := M) f.val).mp f.property]
  simp only [cast_cast,read]

/-- 固定 view の射は更新を保存する。 -/
theorem write_map (s : L.val.State) (v : V) :
    f.val.state (write L s v) = write M (f.val.state s) v := by
  rw [write,f.val.put_comm,(Lens.Fixed.view_lift_iff (A := L) (B := M) f.val).mp f.property]
  simp only [cast_cast,write]

/-- 射の状態成分は制限後の状態に値を取る。 -/
def state (s : States j L) : States j M :=
  ⟨f.val.state s.val,(read_map f s.val).symm ▸ s.property⟩

/-- 制限した状態射で view は変わらない。 -/
theorem get_state (s : States j L) : get j M (state j f s) = get j L s := by
  apply j.injective
  rw [get_spec,get_spec]
  exact read_map f s.val

/-- 制限した状態射と書き込みの可換性。 -/
theorem state_put (s : States j L) (w : W) :
    state j f (put j L s w) = put j M (state j f s) w :=
  Subtype.ext (write_map f s.val (j w))

/-- view 側の成分を恒等とする lens の射。 -/
def arrow : (restrict j L).val ⟶ (restrict j M).val :=
  ⟨state j f,id,get_state j f,state_put j f⟩

/-- 固定 view 間の制限関手。 -/
def restriction : Lens.Fixed V ⥤ Lens.Fixed W where
  obj := restrict j
  map {X Y} g := ⟨arrow j g,
    (Lens.Fixed.view_lift_iff (A := restrict j X) (B := restrict j Y) _).mpr (fun _ => rfl)⟩
  map_id X := by
    apply Subtype.ext
    apply Lens.hom_ext <;> intro <;> rfl
  map_comp g h := by
    apply Subtype.ext
    apply Lens.hom_ext <;> intro <;> rfl

/-- 制限関手の射の状態成分は元の状態射をそのまま使う。 -/
theorem restriction_state (s : States j L) :
    (show States j M from ((restriction j).map f).val.state s).val = f.val.state s.val := rfl

end SHIGURE.Transport.View
