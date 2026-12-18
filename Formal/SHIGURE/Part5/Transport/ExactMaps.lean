import Formal.SHIGURE.Part3.SemanticChanges.NamedStructureMapRestriction
import Formal.SHIGURE.Part1.NameOnlyComposition

/-!
# 構成14.4　原始名の対応上の構造保存射

## Implementation notes

値対象にも実現にも第1章の構造を使う。引き戻しの文脈の型変換は、
既存の名前解釈と文字通りの制限との一致を用いて処理する。
-/

universe u
noncomputable section
namespace SHIGURE.Transport.Exact
open CategoryTheory

variable {K L M : Signature.{u}} {A : Structure K} {B : Structure L} {C : Structure M}

/-- 同じ底にある射を恒等の名前対応上の射と見る。 -/
def overId {A' : Structure K} (h : StructureMap A A') :
    StructureMap A ((SignatureNames.identity K).restrict A') :=
  cast (congrArg₂ StructureMap (Eq.refl A) (SignatureNames.restrict_identity A').symm) h

/-- 恒等対応への移行は担体写像を保つ。 -/
theorem overId_apply {A' : Structure K} (h : StructureMap A A') (s : K.SortType) (x : A.carrier s) :
    (overId h).onSort s x = h.onSort s x := by
  unfold overId
  rw [StructureMap.cast_onSort (Eq.refl A) (SignatureNames.restrict_identity A').symm]
  rfl

/-- 合成された名前対応に沿って構造保存射を合成する。 -/
def overComp (n : SignatureNames K L) (m : SignatureNames L M)
    (f : StructureMap A (n.restrict B)) (g : StructureMap B (m.restrict C)) :
    StructureMap A ((m.comp n).restrict C) :=
  cast (congrArg₂ StructureMap (Eq.refl A) (m.restrict_comp n C).symm) ((n.restrictStructureMap g).comp f)

/-- 各成分では底の sort 対応で添字を合わせて関数を合成する。 -/
theorem overComp_apply (n : SignatureNames K L) (m : SignatureNames L M)
    (f : StructureMap A (n.restrict B)) (g : StructureMap B (m.restrict C))
    (s : K.SortType) (x : A.carrier s) :
    (overComp n m f g).onSort s x = g.onSort (n.onSort s) (f.onSort s x) := by
  unfold overComp
  rw [StructureMap.cast_onSort (Eq.refl A) (m.restrict_comp n C).symm]
  exact n.restrictStructureMap_apply g s (f.onSort s x)

end SHIGURE.Transport.Exact
