import Formal.SHIGURE.Part5.Transport.ProtocolSwap
import Formal.SHIGURE.Part5.Transport.MarkedProtocolKeep

/-!
# 構成14.10b　一つの辺の制限が充満でないことの判定

## Implementation notes

ループの操作と可換しない状態写像でも観測を保存し得る。
この写像を使って実際の許容条件の反映と意味圏の充満性を同時に検査する。
-/

open CategoryTheory
universe v w m
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change.Loop
open SHIGURE.Transport.Execution.Swap
variable {C : Type v} [Category.{w} C] {A : C} (e z t : A ⟶ A)

/-- ループの作用により経路ごとに得る実行。 -/
def action : Paths (Quiver.SingleObj Unit) ⥤ C :=
  Paths.lift (V := Quiver.SingleObj Unit) (C := C) {obj := fun _ => A, map := fun _ => e}

/-- 観測対象を一定とする。 -/
def obs (A : C) : Paths (Quiver.SingleObj Unit) ⥤ C := (Functor.const _).obj A

/-- 長さ一の経路は指定した作用。 -/
theorem edge {a b : Quiver.SingleObj Unit} (i : a ⟶ b) :
    (action e).map ((Paths.of (Quiver.SingleObj Unit)).map i) = e :=
  Category.id_comp _

/-- 全ての経路で観測を保つ図式。 -/
def model (ez : e ≫ z = z) : Over (obs A) :=
  Over.mk (show action e ⟶ obs A from {
    app _ := z
    naturality := by
      intro a b f
      change (action e).map f ≫ z = z ≫ 𝟙 A
      rw [Category.comp_id]
      induction f with
      | nil => exact ((congrArg (· ≫ z) ((action e).map_id _))).trans (Category.id_comp _)
      | cons p i ih =>
        change (action e).map (p ≫ (Paths.of (Quiver.SingleObj Unit)).map i) ≫ _ = _
        rw [(action e).map_comp,Category.assoc,edge]
        change (action e).map p ≫ e ≫ z = _
        rw [ez,ih] })

variable (P : C ⥤ Type m) (x : P.obj A)

/-- ループで可換かどうかをまだ調べていない状態写像。 -/
def record (ez : e ≫ z = z) : Step (obs A) P :=
  ⟨State.underlying (model e z ez), State.underlying (model e z ez), fun _ => t,fun _ => x⟩

/-- ループの可換性が破れると、観測保存だけが残る制限は許容性を反映しない。 -/
theorem loses (ez : e ≫ z = z) (tz : t ≫ z = z) (ne : e ≫ t ≠ t ≫ e) :
    ¬ (record e z t P x ez).Valid ∧ ((record e z t P x ez).keep inclusion).Valid :=
  ⟨fun h => ne (by
    have hc := h.edge (Quiver.SingleObj.toHom ())
    change (action e).map loop ≫ t = t ≫ (action e).map loop at hc
    rwa [show (action e).map loop = e from edge e _] at hc),
    State.lawful_pull _ (State.lawful _),State.lawful_pull _ (State.lawful _),
    fun i => False.elim i.property,fun _ => tz⟩

/-- 取り除いた一辺と可換しない射のため、意味圏の制限関手は充満でない。 -/
theorem not_full (ez : e ≫ z = z) (tz : t ≫ z = z) (ne : e ≫ t ≠ t ≫ e) :
    ¬ (select inclusion (obs A)).Full := by
  intro h
  let points := (Functor.const C).obj Unit
  let g := ((record e z t points () ez).keep inclusion).arrow (loses e z t points () ez tz ne).2
  obtain ⟨f,hf⟩ := h.map_surjective (X := model e z ez) (Y := model e z ez) g
  have he : f.left.app ((paths inclusion).obj vertex) = t := congrArg
    (fun k => k.left.app vertex) hf
  have c := f.left.naturality loop
  rw [he] at c
  change (action e).map loop ≫ t = t ≫ (action e).map loop at c
  rw [show (action e).map loop = e from edge e _] at c
  exact ne c

end SHIGURE.Transport.Execution.Marked.Change.Loop
