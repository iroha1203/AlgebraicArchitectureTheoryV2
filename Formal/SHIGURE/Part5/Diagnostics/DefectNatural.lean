import Formal.SHIGURE.Part5.Diagnostics.DefectSix

/-!
# 定理16.3　欠損の六項列の自然性

## Implementation notes

本文の二段階の比較を線形写像の組として扱う。組の間の射は三つの縦の線形写像と
二つの可換式で与える。核には `LinearMap.restrict`、余核には `Submodule.mapQ` を使う。
六つの縦の写像を別々に指定すると比較との対応が失われるため、前段・合成・後段の
各可換式から同じ構成で誘導する。自然性には次元の仮定を要しない。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Defect

variable {K A B C A' B' C' : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
  [AddCommGroup A'] [Module K A'] [AddCommGroup B'] [Module K B'] [AddCommGroup C'] [Module K C']
  {f : A →ₗ[K] B} {f' : A' →ₗ[K] B'} {u : A →ₗ[K] A'} {v : B →ₗ[K] B'}
  (hf : v.comp f = f'.comp u)

/-- 定理16.3 の自然性の入力である一つの可換正方形から、始域の縦の写像を核に制限する。 -/
def mapKer : f.ker →ₗ[K] f'.ker :=
  u.restrict fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    change (f'.comp u) x = 0
    rw [← hf, LinearMap.comp_apply, hx, map_zero]

/-- 定理16.3 の同じ可換正方形で終域の縦の写像が像を保つことから、余核の射を得る。 -/
def mapCoker : Coker f →ₗ[K] Coker f' :=
  f.range.mapQ f'.range v (by
    rintro _ ⟨x, rfl⟩
    exact ⟨u x, (LinearMap.congr_fun hf x).symm⟩)

/-- 定理16.3 の可換正方形に対する `mapKer` の API。核の元の値を始域の写像で移す。 -/
theorem mapKer_val (x : f.ker) : (mapKer hf x).val = u x.val := rfl

/-- 定理16.3 の可換正方形に対する `mapCoker` の API。余核の代表元を終域の写像で移す。 -/
theorem mapCoker_apply (y : B) : mapCoker hf (f.range.mkQ y) = f'.range.mkQ (v y) := rfl

variable {g : B →ₗ[K] C} {g' : B' →ₗ[K] C'} {w : C →ₗ[K] C'} (hg : w.comp g = g'.comp v)

include hf hg in
/-- 定理16.3 の二段階の比較の間の射から、合成の核と余核に使う外側の可換式を導く補題。 -/
theorem comp_square : w.comp (g.comp f) = (g'.comp f').comp u := by
  rw [← LinearMap.comp_assoc, hg, LinearMap.comp_assoc, hf, LinearMap.comp_assoc]

/-- 定理16.3 の自然性。体上の二段階の比較の間の任意の射（前段の可換式 `hf` と
後段の可換式 `hg`）について、包含から最後の射影まで五つの正方形が同時に可換となる。 -/
theorem six_natural :
    (mapKer (comp_square hf hg)).comp (includeKer f g) =
      (includeKer f' g').comp (mapKer hf) ∧
    (mapKer hg).comp (restrictKer f g) =
      (restrictKer f' g').comp (mapKer (comp_square hf hg)) ∧
    (mapCoker hf).comp (cancel f g) = (cancel f' g').comp (mapKer hg) ∧
    (mapCoker (comp_square hf hg)).comp (push f g) =
      (push f' g').comp (mapCoker hf) ∧
    (mapCoker hg).comp (project f g) =
      (project f' g').comp (mapCoker (comp_square hf hg)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact LinearMap.ext fun _ => rfl
  · exact LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun hf x.val)
  · exact LinearMap.ext fun _ => rfl
  · apply LinearMap.ext
    intro y
    obtain ⟨b, rfl⟩ := f.range.mkQ_surjective y
    exact congrArg (g'.comp f').range.mkQ (LinearMap.congr_fun hg b)
  · apply LinearMap.ext
    intro z
    obtain ⟨c, rfl⟩ := (g.comp f).range.mkQ_surjective z
    rfl

end SHIGURE.Diagnostic.Defect
