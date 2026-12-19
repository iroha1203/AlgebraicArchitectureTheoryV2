import Formal.SHIGURE.Part5.Diagnostics.DeformLaw
import Formal.SHIGURE.Part5.Diagnostics.DeformCoherentStep
import Formal.SHIGURE.Part5.Diagnostics.DeformCoherentComp

/-!
# 定理16.22　同じ混合列での二つの領域

## Implementation notes

小さい領域での列を添字にし、各段で包含を保ったまま大きな領域を指定する。細分を逆向きに使うところでは大きい側も粗い領域の逆像でなければならない。任意の細かい領域を像に送ると再び引き戻したときに余分な点が入る。
-/

universe u v w r s t j
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {S I : Type s} {V : I → Type t} {D : ReadingData.{s,t,j} S I V}
  {K L : Cells.{u}} {T : Type v}
variable {p q z : Stage.{u,v,s,t,j} D}

/-- 定理16.22 の同じ入力で、比較する大きい領域の型。 -/
abbrev Upper (p : Stage.{u,v,s,t,j} D) := {B : Set p.T // p.A ⊆ B}

/-- 定理16.22 の同じ段階で支持領域だけを広げる。 -/
def Stage.widen (p : Stage.{u,v,s,t,j} D) (B : Upper p) :=
  { p with A := B.val }

/-- 定理16.22 の細分は二つの領域を同時に逆像にする。 -/
def Stage.upstairs (p : Stage.{u,v,s,t,j} D) {F : Type v} (q : S → F)
    (h : Function.Surjective q) (ρ : F → p.T) (e : p.P.q = ρ ∘ q) (B : Upper p) :
    Upper (p.finer q h ρ e) :=
  ⟨ρ ⁻¹' B.val, Set.preimage_mono B.property⟩

/-- 定理16.22 の領域を広げた後の選択。 -/
theorem Stage.widen_data (B : Upper p) : (p.widen B).P = p.P ∧ (p.widen B).A = B.val :=
  ⟨rfl,rfl⟩

/-- 定理16.22 の大きい領域を細分へ持ち上げる式。 -/
theorem Stage.upstairs_val {F : Type v} (q : S → F) (h : Function.Surjective q)
    (ρ : F → p.T) (e : p.P.q = ρ ∘ q) (B : Upper p) :
    (p.upstairs q h ρ e B).val = ρ ⁻¹' B.val := rfl

/-- 定理16.22 の同じ混合列の各段に大きい領域を置く。写像や可換式は指定しない。 -/
inductive Nested : {p z : Stage.{u,v,s,t,j} D} → Route.{u,v,w,s,t,j} p z →
    Upper p → Upper z → Type (max (u+1) (v+1) (w+1) s t j) where
  /-- 空列では同じ包含。 -/
  | nil {p : Stage.{u,v,s,t,j} D} (B : Upper p) : Nested (.nil p) B B
  /-- 基本変形では同じ領域を使う。 -/
  | move {p z : Stage.{u,v,s,t,j} D} {L : Cells.{u}} {W : Support L p.T}
      (d : Basic.{u,v,w} p.P.support W) {tail : Route (p.move d) z} {B : Upper p} {C : Upper z}
      (t : Nested tail B C) : Nested (.move d tail) B C
  /-- 細分の後では二つとも逆像にする。 -/
  | refine {p z : Stage.{u,v,s,t,j} D} {F : Type v} (q : S → F)
      (h : Function.Surjective q) (ρ : F → p.T) (e : p.P.q = ρ ∘ q)
      {tail : Route (p.finer q h ρ e) z} {B : Upper p} {C : Upper z}
      (t : Nested tail (p.upstairs q h ρ e B) C) : Nested (.refine q h ρ e tail) B C
  /-- 逆細分では対応する粗い二つの領域に戻す。 -/
  | back {p z : Stage.{u,v,s,t,j} D} {F : Type v} (q : S → F)
      (h : Function.Surjective q) (ρ : F → p.T) (e : p.P.q = ρ ∘ q)
      {tail : Route p z} {B : Upper p} {C : Upper z}
      (t : Nested tail B C) : Nested (.back q h ρ e tail) (p.upstairs q h ρ e B) C

/-- 定理16.22 の大きい領域での列。全ての操作と reading は元の列から取る。 -/
def Nested.upper {d : Route.{u,v,w,s,t,j} p z} {B : Upper p} {C : Upper z}
    (t : Nested d B C) : Route.{u,v,w,s,t,j} (p.widen B) (z.widen C) := by
  induction t with
  | nil => exact .nil _
  | move d _ ih => exact .move d ih
  | refine q h ρ e _ ih => exact .refine q h ρ e ih
  | @back p z F q h ρ e _ B _ _ ih => exact .back (p := p.widen B) q h ρ e ih

end SHIGURE.Diagnostic.Deformation
