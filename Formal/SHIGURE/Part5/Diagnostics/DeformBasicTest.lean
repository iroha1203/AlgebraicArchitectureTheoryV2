import Formal.SHIGURE.Part5.Diagnostics.DeformBasic
import Formal.SHIGURE.Part5.Diagnostics.DivideInverseTest
import Formal.SHIGURE.Part5.Diagnostics.DeformPreimage
import Formal.SHIGURE.Part5.Diagnostics.DeformBothDual

/-!
# 定理16.22　ループの再分割と逆像の検査

## Implementation notes

同じループで辺分割と逆操作を具体化する。支持単調性を破る表には到達できないこと、細分の全射性がなければ可視セルを失うことも検査する。
-/

universe u r
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L M : Cells.{u}} {Λ : Type r} [CommRing Λ]

open Example

/-- 定理16.22 の三重出現を分割する一歩。 -/
def loop_step : Basic.{0,0,0} supported (Division.support () supported) :=
  .divide supported ()

/-- 定理16.22 の分割したループを全出現から復元する一歩。 -/
def loop_join : Basic.{0,0,0} (Division.support () supported)
    (Division.pattern () supported).oldSupport := .join (Division.pattern () supported)

/-- 定理16.22 の三重出現を復元する一歩を全支持で双対化する。 -/
def loop_reverse :=
  (loop_join.both ℤ (loop_step.mono supported_mono) Set.univ).pullEquiv

/-- 定理16.22 の単調なループから、辺だけが見える表への操作は存在しない。 -/
theorem impossible_step : IsEmpty (Basic.{0,0,0} supported unsupported) :=
  ⟨fun d => unsupported_fails (d.mono supported_mono)⟩

/-- 定理16.22 の二点から一点への細分は可視な辺名を保持する。 -/
theorem bare_refinement :
    let h : Function.Surjective (fun _ : Bool => ()) := fun _ => ⟨true,rfl⟩
    let m := inverseNames (Support.generated_mono (K := Division.bare)
      (fun _ => (Set.univ : Set Unit))) h Set.univ
    ∀ a, (m.e a).val = a.val :=
  fun _ => rfl

/-- 定理16.22 の全射性を外したとき、像にない一点を支持とするセルは消える。 -/
theorem missed_support :
    (∃ t : Bool, t ∈ ({true} : Set Bool) ∧ t ∈ (Set.univ : Set Bool)) ∧
    ¬ ∃ t : Unit, t ∈ (fun _ => false) ⁻¹' ({true} : Set Bool) ∧
      t ∈ (fun _ => false) ⁻¹' (Set.univ : Set Bool) :=
  ⟨⟨true,rfl,Set.mem_univ _⟩,fun ⟨_,ht,_⟩ => Bool.false_ne_true ht⟩

end SHIGURE.Diagnostic.Deformation
