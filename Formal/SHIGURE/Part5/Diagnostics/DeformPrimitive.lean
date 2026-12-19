import Formal.SHIGURE.Part5.Diagnostics.DeformComponent
import Formal.SHIGURE.Part5.Diagnostics.DeformAddMap
import Formal.SHIGURE.Part5.Diagnostics.DeformDivideMap

/-!
# 定理16.22　二つの原始収縮に対する命題16.2 の比較射

## Implementation notes

全ラベルの比較は Input.comparison_eq により成分から構成される。各成分の短複体の射を零延長してから比較すれば、表示の同型を介さず同じ定義16.1 の複体に対してホモトピー同値の順射を同定できる。
-/

universe u v w r s t
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {S I : Type s} {V : I → Type t} {D : ReadingData S I V}
  {K L : Cells.{u}} {T : Type v}

/-- 定理16.22 の強変形収縮の支持条件は、支持を同じ集合と交差させても成り立つ。 -/
theorem Strong.Supported.inter {Λ : Type r} [CommRing Λ] {U : Support K T} {W : Support L T}
    {d : Strong K L Λ} (hd : d.Supported U W) (B : Set T) :
    d.Supported (U.restrict B) (W.restrict B) where
  r := hd.r.inter B
  s := hd.s.inter B
  h₀ x y h := Set.inter_subset_inter_left B (hd.h₀ x y h)
  h₁ x y h := Set.inter_subset_inter_left B (hd.h₁ x y h)

namespace Addition

/-- 定理16.22 の三角形追加後の定義16.1 の入力。 -/
def expanded (P : Input D K T) (e : K.E) : Input D (cells (K := K) e) T :=
  { P with support := support e P.support, mono := mono e P.support P.mono }

/-- 定理16.22 の三角形追加は reading を保ち、指定された新しい支持を持つ。 -/
theorem expanded_eq (P : Input D K T) (e : K.E) :
    (expanded P e).q = P.q ∧ (expanded P e).support = support e P.support := ⟨rfl,rfl⟩

/-- 定理16.22 の三角形追加の原始収縮。命題16.2 の各成分は任意領域で同じ収縮の双対になる。 -/
theorem component (P : Input D K T) (e : K.E) (Λ : Type r) [CommRing Λ]
    (B : Set T) (l : Label D.value) :
    let Q := expanded P e
    let d := strong (K := K) e Λ
    let hd := strong_supported e Λ P.support
    Three.map ((Q.restrict B).component (P.restrict B) Λ (cellMap e) id rfl
      (compatible e) ((maps e P.support).restrict (Set.mapsTo_id B)) l) =
      (d.restrict (hd.inter B) (P.restrict B).mono (Q.restrict B).mono
        (labelSet D.value P.q P.surj l)).pullEquiv.hom :=
  component_eq_pull (expanded P e) P Λ (r (K := K) e Λ) (strong_supported e Λ P.support).r
    (cellMap e) (compatible e) (maps e P.support) (r_eq e Λ) B l

end Addition

namespace Division

/-- 定理16.22 の辺分割後の定義16.1 の入力。 -/
def expanded (P : Input D K T) (e : K.E) : Input D (cells (K := K) e) T :=
  { P with support := support e P.support, mono := mono e P.support P.mono }

/-- 定理16.22 の辺分割は reading を保ち、指定された新しい支持を持つ。 -/
theorem expanded_eq (P : Input D K T) (e : K.E) :
    (expanded P e).q = P.q ∧ (expanded P e).support = support e P.support := ⟨rfl,rfl⟩

/-- 定理16.22 の辺分割の原始収縮。命題16.2 の各成分は任意領域で同じ収縮の双対になる。 -/
theorem component (P : Input D K T) (e : K.E) (Λ : Type r) [CommRing Λ]
    (B : Set T) (l : Label D.value) :
    let Q := expanded P e
    let d := strong (K := K) e Λ
    let hd := strong_supported e Λ P.support P.mono
    Three.map ((Q.restrict B).component (P.restrict B) Λ (cellMap e) id rfl
      (compatible e) ((maps e P.support).restrict (Set.mapsTo_id B)) l) =
      (d.restrict (hd.inter B) (P.restrict B).mono (Q.restrict B).mono
        (labelSet D.value P.q P.surj l)).pullEquiv.hom :=
  component_eq_pull (expanded P e) P Λ (r (K := K) e Λ) (strong_supported e Λ P.support P.mono).r
    (cellMap e) (compatible e) (maps e P.support) (r_eq e Λ) B l

end Division

end SHIGURE.Diagnostic.Deformation
