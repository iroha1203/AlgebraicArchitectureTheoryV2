import Formal.SHIGURE.Part5.Numbering.NumberGraph
import Formal.SHIGURE.Part5.Geometry.EtaleFiber

/-!
# 命題D.9・定理16.32　試験スキーム上に引き戻した切断

## Implementation notes

番号付け後の切断を試験スキーム上に引き戻し、その像が元の像の逆像であることを示す。
これにより試験スキームが非連結でも全切断の像による分割を引き戻せる。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

open SHIGURE.SmallEtale Opposite
variable {U R : Scheme.{u}} (q : R ⟶ U) (s : U ⟶ R) (hs : s ≫ q = 𝟙 U)

/-- 命題D.9 の分裂した被覆の一つの切断を小 étale site 上の対象に引き戻す。 -/
def aboveSection (T : U.Etale) : (overBase T).left ⟶ above q T :=
  (change_isPullback q T).lift (𝟙 _) ((overBase T).hom ≫ s)
    (by rw [Category.id_comp, Category.assoc, hs]; exact (Category.comp_id _).symm)

/-- 命題D.9 の引き戻し後も切断である。 -/
theorem aboveSection_fst (T : U.Etale) : aboveSection q s hs T ≫ changeFst q T = 𝟙 _ :=
  (change_isPullback q T).lift_fst _ _ _

/-- 命題D.9 の切断の元の被覆への射影。 -/
theorem aboveSection_snd (T : U.Etale) :
    aboveSection q s hs T ≫ (overBase ((change q).obj T)).hom = (overBase T).hom ≫ s :=
  (change_isPullback q T).lift_snd _ _ _

/-- 命題D.9 の分裂した被覆の各切断の引き戻し正方形。 -/
theorem aboveSection_isPullback (T : U.Etale) :
    IsPullback (aboveSection q s hs T) (overBase T).hom (overBase ((change q).obj T)).hom s := by
  refine IsPullback.of_right ?_ (aboveSection_snd q s hs T) (change_isPullback q T)
  rw [aboveSection_fst, hs]
  exact IsPullback.id_horiz _

/-- 命題D.9 の分割を引き戻すための像の判定。 -/
theorem mem_range_aboveSection (T : U.Etale) (y : above q T) :
    y ∈ Set.range (aboveSection q s hs T) ↔
      (overBase ((change q).obj T)).hom y ∈ Set.range s := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(overBase T).hom z, congrArg (fun f : (overBase T).left ⟶ R => f z)
      (aboveSection_snd q s hs T).symm⟩
  · rintro ⟨z, hz⟩
    obtain ⟨x, h, _⟩ := Scheme.exists_preimage_of_isPullback
      (aboveSection_isPullback q s hs T) y z hz.symm
    exact ⟨x, h⟩

/-- 命題D.9 の切断の開埋込みとしての性質は試験スキーム上でも保たれる。 -/
instance open_aboveSection [IsOpenImmersion s] (T : U.Etale) :
    IsOpenImmersion (aboveSection q s hs T) :=
  MorphismProperty.of_isPullback (aboveSection_isPullback q s hs T).flip inferInstance

/-- 命題D.9 の切断による評価に必要な近傍に対する自然性。 -/
theorem aboveSection_naturality {T V : U.Etale} (f : T ⟶ V) :
    aboveSection q s hs T ≫ ((Scheme.Etale.forget R).map ((change q).map f)).left =
      ((Scheme.Etale.forget U).map f).left ≫ aboveSection q s hs V := by
  apply (change_isPullback q V).hom_ext
  · rw [Category.assoc, ← (change_map_isPullback q f).w, ← Category.assoc,
      aboveSection_fst, Category.id_comp, Category.assoc, aboveSection_fst, Category.comp_id]
  · rw [Category.assoc, Over.w, aboveSection_snd, Category.assoc, aboveSection_snd,
      ← Category.assoc, Over.w]

end SHIGURE.Diagnostic.Numbering
