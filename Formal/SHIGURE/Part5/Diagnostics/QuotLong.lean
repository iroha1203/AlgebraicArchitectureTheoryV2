import Formal.SHIGURE.Part5.Diagnostics.QuotLow

/-!
# 定理16.6　短完全列から得る五項

## Implementation notes

適合空間との同定に先立ち、Q の一次コホモロジーをそのまま使う。後続で連結射の引数を移せるよう各完全性を線形写像の核と像で表す。
-/

open CategoryTheory CategoryTheory.Limits Finsupp Module
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の退化部分への制限が誘導する一次の射。 -/
abbrev restrictH := (HomologicalComplex.homologyMap (ρ m hm) 1).hom

/-- 定理16.6 の Q の一次から P の二次への連結射。 -/
abbrev connect := ((shortExact m hm).δ 1 2 rfl).hom

/-- 定理16.6 の P から細側への二次の評価。 -/
abbrev evalH₂ := (HomologicalComplex.homologyMap (eps m hm) 2).hom

/-- 定理16.6 の細側の一次における完全性。 -/
theorem range_b : LinearMap.range (b m hm) = LinearMap.ker (restrictH m hm) :=
  ((shortExact m hm).homology_exact₂ 1).moduleCat_range_eq_ker

/-- 定理16.6 の Q の一次における完全性。 -/
theorem range_restrictH : LinearMap.range (restrictH m hm) = LinearMap.ker (connect m hm) :=
  ((shortExact m hm).homology_exact₃ 1 2 rfl).moduleCat_range_eq_ker

/-- 定理16.6 の P の二次における完全性。 -/
theorem range_connect : LinearMap.range (connect m hm) = LinearMap.ker (evalH₂ m hm) :=
  ((shortExact m hm).homology_exact₁ 1 2 rfl).moduleCat_range_eq_ker

end SHIGURE.Diagnostic.Image
