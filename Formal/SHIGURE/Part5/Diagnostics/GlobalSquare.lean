import Formal.SHIGURE.Part5.Diagnostics.GlobalRow

/-!
# 定理16.25　交差への比較正方形から得る写像

## Implementation notes

零次と一次で同じ可換式を使う。交差の一次で消える像を元の空間の部分空間にしておくと、局所比較の逆による射影をそのまま計算できる。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
namespace Global
open LinearMap Defect
variable {k A B C D : Type*} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    [AddCommGroup D] [Module k D] (r : A →ₗ[k] B) (s : C →ₗ[k] D)
    (L : A →ₗ[k] C) (T : B →ₗ[k] D)
    (h : ∀ x, T (r x) = s (L x))

/-- 定理16.25 の q。式(16.24b) の零次の可換性で余核を移す。 -/
def quotMap : Left r →ₗ[k] Left s :=
  r.range.mapQ s.range T (by
    rintro _ ⟨x,rfl⟩
    exact ⟨L x,(h x).symm⟩)

/-- 定理16.25 の q の代表元上での公式。 -/
theorem quotMap_mk (x : B) :
    quotMap r s L T h (Submodule.Quotient.mk x) = Submodule.Quotient.mk (T x) := rfl

/-- 定理16.25 の p。式(16.24b) の一次の可換性で核を移す。 -/
def kerMap : Right r →ₗ[k] Right s :=
  (L.comp r.ker.subtype).codRestrict s.ker fun x => by
    change s (L x) = 0
    rw [← h,show r x = 0 from x.property, map_zero]

/-- 定理16.25 の p は局所比較の直和の制限。 -/
theorem kerMap_val (x : Right r) : (kerMap r s L T h x).val = L x := rfl

/-- 定理16.25 の Z。交差の一次比較で消える差制限の像。 -/
abbrev lost := LinearMap.range r ⊓ LinearMap.ker T

end Global

end SHIGURE.Diagnostic.Gluing
