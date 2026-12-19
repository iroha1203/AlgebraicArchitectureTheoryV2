import Formal.SHIGURE.Part5.Diagnostics.MayerArea
import Formal.SHIGURE.Part5.Diagnostics.DefectSix

/-!
# 定理16.25　長完全列の五項から得る二つの局所項

## Implementation notes

式(16.24b) の五項を線形写像 r, δ, i, s で扱う。余核と核に定理16.3 と同じ表示を使うことで、元の比較の余核で代表を計算できる。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
namespace Global
open LinearMap Defect
variable {k A B C D E : Type*} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    [AddCommGroup D] [Module k D] [AddCommGroup E] [Module k E]
    (r : A →ₗ[k] B) (δ : B →ₗ[k] C) (i : C →ₗ[k] D) (s : D →ₗ[k] E)

/-- 定理16.25 の Q。零次の差制限 r の余核。 -/
abbrev Left := Coker r

/-- 定理16.25 の P。一次の差制限 s の核。 -/
abbrev Right := ker s

/-- 定理16.25 の j。交差の零次での完全性から連結射を余核へ降ろす。 -/
def enter (hr : Function.Exact r δ) : Left r →ₗ[k] C :=
  r.range.liftQ δ (le_of_eq hr.linearMap_ker_eq.symm)

/-- 定理16.25 の j は代表元の連結像を返す。 -/
theorem enter_mk (hr : Function.Exact r δ) (x : B) :
    enter r δ hr (Submodule.Quotient.mk x) = δ x := rfl

/-- 定理16.25 の t。二領域の一次での完全性から像を核に制限する。 -/
def leave (hs : Function.Exact i s) : C →ₗ[k] Right s :=
  i.codRestrict (ker s) (fun x => (hs _).mpr ⟨x,rfl⟩)

/-- 定理16.25 の t は和集合からの制限そのもの。 -/
theorem leave_val (hs : Function.Exact i s) (x : C) :
    (leave i s hs x).val = i x := rfl

end Global

end SHIGURE.Diagnostic.Gluing
