import Formal.SHIGURE.Part5.Diagnostics.AddRename
import Formal.SHIGURE.Part5.Diagnostics.AddSupported
import Formal.SHIGURE.Part5.Diagnostics.RenameTest

/-!
# 定理16.22　三角形の再展開と支持の検査

## Implementation notes

一辺だけのループでは三つの異なる辺を選べないが、追加後には同じ始終点のまま逆パターンがあり、再展開同型で四つの名前が戻る。支持を差し替えた場合は基底の一致だけでは収縮を制限できない。
-/

universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L : Cells.{u}} {T : Type v} {U : Support K T} {W : Support L T}

namespace Addition
open Example

/-- 定理16.22 の例。一つのループだけでは三角形追加の逆パターンは得られない。 -/
theorem no_sparse_pattern : IsEmpty (Pattern sparse) :=
  ⟨fun p => p.ec (show p.e = p.c from Subsingleton.elim (α := Unit) _ _)⟩

/-- 定理16.22 の例。ループへの追加で得る逆パターンで、再展開時に指定名を復元する。 -/
theorem sparse_pattern :
    let p := pattern () sparse
    p.rename.v none = none ∧ p.rename.e none = none ∧
      p.rename.e (some none) = some none ∧ p.rename.f none = none :=
  (pattern () sparse).rename_new

/-- 定理16.22 の同じ逆パターンで元のループは残り、追加された二辺は残らない。 -/
theorem sparse_stays :
    let p := pattern () sparse
    p.Stays p.e ∧ ¬ p.Stays p.c ∧ ¬ p.Stays p.b := by
  intro p
  exact ⟨⟨p.ec,p.eb⟩,fun h => h.1 rfl,fun h => h.2 rfl⟩

/-- 定理16.22 の例。ループへの追加で実際に両鎖写像とホモトピーの支持が保たれる。 -/
theorem sparse_supported (Λ : Type*) [CommRing Λ] :
    (strong (K := loop) () Λ).Supported sparse (support (K := loop) () sparse) :=
  strong_supported (K := loop) () Λ sparse

/-- 定理16.22 の例。追加前の辺の支持を全支持に変えると、送る写像で支持が保たれない。 -/
theorem sparse_chain_fails :
    ¬ (s (K := loop) () ℤ).Supported (Support.generated loop (fun _ => Set.univ))
      (support () sparse) := by
  intro h
  have i := h.e () (some (some ()))
  rw [s_e,Finsupp.single_eq_same] at i
  exact i one_ne_zero (show () ∈ (Support.generated loop (fun _ => Set.univ)).e ()
    from ⟨Set.mem_univ _,Set.mem_univ _⟩)

/-- 定理16.22 の例。同じ支持の変更で収縮の支持条件も破れる。 -/
theorem sparse_strong_fails :
    ¬ (strong (K := loop) () ℤ).Supported (Support.generated loop (fun _ => Set.univ))
      (support () sparse) :=
  fun h => sparse_chain_fails h.s

end Addition

end SHIGURE.Diagnostic.Deformation
