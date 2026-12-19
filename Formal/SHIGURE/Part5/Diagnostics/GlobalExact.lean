import Formal.SHIGURE.Part5.Diagnostics.GlobalRow

/-!
# 定理16.25　大域一次コホモロジーを中項とする短完全列

## Implementation notes

体上の五項と三箇所の完全性は式(16.24b) に由来する。実セルでは
`Area.exact_sequence` の零次から `hr`, `hi` を、一次から `hs` を得る。
中央の完全性は余核への全射と核からの単射を合成して元の長完全列に帰着させる。
この方法なら、短完全列の分裂を選ばずに比較で使う `enter` と `leave` を保てる。
-/

namespace SHIGURE.Diagnostic.Gluing.Global

variable {k A B C D E : Type*} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    [AddCommGroup D] [Module k D] [AddCommGroup E] [Module k E]
    (r : A →ₗ[k] B) (δ : B →ₗ[k] C) (i : C →ₗ[k] D) (s : D →ₗ[k] E)

/-- 定理16.25 の左端。式(16.24b) の交差の零次での完全性から `enter` の単射性を得る。 -/
theorem enter_injective (hr : Function.Exact r δ) :
    Function.Injective (enter r δ hr) :=
  LinearMap.injective_range_liftQ_of_exact hr

/-- 定理16.25 の右端。式(16.24b) の二領域の一次での完全性により
差制限の核の任意の元を `leave` に沿って和集合へ持ち上げる。 -/
theorem leave_surjective (hs : Function.Exact i s) :
    Function.Surjective (leave i s hs) := by
  intro y
  obtain ⟨x, hx⟩ := (hs y.val).mp y.property
  exact ⟨x, Subtype.ext hx⟩

/-- 定理16.25 の短完全列の中項。式(16.24b) の両隣での完全性で定まる
`enter` と `leave` に、和集合の一次での完全性を移す。 -/
theorem enter_leave_exact (hr : Function.Exact r δ) (hi : Function.Exact δ i)
    (hs : Function.Exact i s) :
    Function.Exact (enter r δ hr) (leave i s hs) := by
  apply (Function.Surjective.comp_exact_iff_exact r.range.mkQ_surjective).mp
  apply (Function.Injective.comp_exact_iff_exact s.ker.subtype_injective).mp
  exact hi

end SHIGURE.Diagnostic.Gluing.Global
