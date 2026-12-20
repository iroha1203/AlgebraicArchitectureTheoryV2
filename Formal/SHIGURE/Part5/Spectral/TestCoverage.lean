import Formal.SHIGURE.Part5.Spectral.TestLocal
import Mathlib.CategoryTheory.Sites.Coverage

/-!
# 定理D.8・16.32　試験スキームの étale 被覆

## Implementation notes

被覆は基底上で全点を覆う étale 近傍の族を標準的に持ち上げて生成する。
試験対象の圏がすべての引き戻しを持つとは限らないので、基底上で引き戻してから
因数分解を与える Coverage を使う。空スキームの空被覆もこの条件を満たす。
-/

open CategoryTheory CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

variable {G : SchemePF.{u}} {P : ObjectProperty (CoGrothendieck G)}
  (stable : ∀ (Y : P.FullSubcategory) (U : Y.obj.base.Etale),
    P (CoGrothendieck.domainCartesianLift Y.obj.fiber (overBase U).hom))
  (Y : P.FullSubcategory) (U : Y.obj.base.Etale)

/-- 定理D.8 の標準的な被覆候補。射は各 étale 近傍の Cartesian な持ち上げ。 -/
abbrev family {I : Type u} (D : I → Y.obj.base.Etale) : Presieve Y :=
  Presieve.ofArrows (fun i => restrict stable Y (D i)) (fun i => arrow stable Y (D i))

/-- 定理D.8 の試験スキーム上の被覆。基底の étale 被覆の引き戻しを使う。 -/
def coverage : Coverage P.FullSubcategory where
  coverings X R := ∃ (I : Type u) (D : I → X.obj.base.Etale),
    (∀ x : X.obj.base, ∃ i y, (overBase (D i)).hom y = x) ∧ R = family stable X D
  pullback {X Z} f R h := by
    obtain ⟨I, D, hd, rfl⟩ := h
    let D' (i : I) := (change f.hom.base).obj (D i)
    refine ⟨family stable Z D', ⟨I, D', ?_, rfl⟩, ?_⟩
    · intro x
      obtain ⟨i, y, hy⟩ := hd (f.hom.base x)
      obtain ⟨a, _, ha⟩ := Scheme.exists_preimage_of_isPullback
        (change_isPullback f.hom.base (D i)) y x hy
      exact ⟨i, a, ha⟩
    · rintro _ _ ⟨i⟩
      have e : (arrow stable Z (D' i) ≫ f).hom.base =
          changeFst f.hom.base (D i) ≫ (overBase (D i)).hom :=
        (change_isPullback f.hom.base (D i)).w.symm
      exact ⟨_, factor stable _ _ e, arrow stable X (D i), .mk i, factor_arrow stable _ _ e⟩

/-- 定理16.32 の試験対象の圏に、étale 被覆で生成する位相を入れる。 -/
abbrev topology := (coverage stable).toGrothendieck

/-- 定理D.8 の基底上で全点を覆う族は標準被覆を与える。 -/
theorem family_mem {I : Type u} (D : I → Y.obj.base.Etale)
    (hd : ∀ x : Y.obj.base, ∃ i y, (overBase (D i)).hom y = x) :
    family stable Y D ∈ (coverage stable).coverings Y :=
  ⟨I, D, hd, rfl⟩

end SHIGURE.Diagnostic.Tests
