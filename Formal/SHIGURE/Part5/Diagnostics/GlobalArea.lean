import Formal.SHIGURE.Part5.Diagnostics.GlobalExact
import Formal.SHIGURE.Part5.Diagnostics.DefectFinite

/-!
# 定理16.25　和集合の一次の短完全列

## Implementation notes

式(16.24b) の交差の零次から交差の一次までを取り出す。局所の二項は各領域のコホモロジーの直和であり、余核の商と核の部分空間を元の比較と同じ加群に取る。
-/

open CategoryTheory
universe u v w i r
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {K M N : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}
open HomologicalComplex Global Defect
namespace Area
variable (P : Area K T I) (k : Type r) [Field k] (A B : Set T)

/-- 定理16.25 の Q。零次差制限の余核。 -/
abbrev QSpace := Left (P.toMeet k A B 0).hom

/-- 定理16.25 の P。一次差制限の核。 -/
abbrev PSpace := Right (P.toMeet k A B 1).hom

/-- 定理16.25 の Q から和集合の一次への写像。 -/
abbrev j := enter (P.toMeet k A B 0).hom (P.delta k A B 0).hom
  (P.exact_sequence k A B 0).2.1

/-- 定理16.25 の和集合の一次から P への写像。 -/
abbrev t := leave (P.toLocal k A B 1).hom (P.toMeet k A B 1).hom
  (P.exact_sequence k A B 1).1

/-- 定理16.25 の j は代表元を連結像に送る。 -/
theorem j_mk (z : ((P.meet A B).complex k).homology 0) :
    P.j k A B (Submodule.Quotient.mk z) = (P.delta k A B 0).hom z := rfl

/-- 定理16.25 の t は局所制限を与える。 -/
theorem t_val (x : ((P.part (A ∪ B)).complex k).homology 1) :
    (P.t k A B x).val = (P.toLocal k A B 1).hom x := rfl

/-- 定理16.25 の短完全列の左端。 -/
theorem j_injective : Function.Injective (P.j k A B) :=
  enter_injective _ _ _

/-- 定理16.25 の短完全列の中項。 -/
theorem j_t_exact : Function.Exact (P.j k A B) (P.t k A B) :=
  enter_leave_exact _ _ _ _ (P.exact_sequence k A B 0).2.1
    (P.exact_sequence k A B 0).2.2 (P.exact_sequence k A B 1).1

/-- 定理16.25 の短完全列の右端。 -/
theorem t_surjective : Function.Surjective (P.t k A B) := leave_surjective _ _ _

/-- 定理16.25 の欠損で用いる有限次元性。定義16.1 の有限ラベルを使う。 -/
theorem finite_part [Finite I] :
    FiniteDimensional k (((P.part A).complex k).homology 1) :=
  Input.finite_homology k 1 (Family.finite_complex_X _ k 1)

end Area

end SHIGURE.Diagnostic.Gluing
