import Formal.SHIGURE.Part5.Geometry.EtaleLocalRing
import Mathlib.CategoryTheory.Filtered.Final

/-!
# 補題D.1　幾何点を通るアフィン étale 近傍

## Implementation notes

アフィン開被覆は個々の細分の存在証明に使う。被覆から選んだ一つの開集合に
近傍を固定すると、平行射の等化に必要な細分をさらに取れない。そこで持ち上げを
保つ射をすべて含む充満部分圏を使い、包含の始性で大域関数環の余極限を比較する。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section
universe u
namespace SHIGURE.SmallEtale
variable {B : Scheme.{u}} {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ B)

/-- 補題D.1 の近傍の細分。幾何点の体のスペクトラムは一点なので、
その像を含むアフィン開集合に持ち上げが因子化する。 -/
theorem exists_affine {U : B.Etale} (y : (lifts x).obj U) :
    ∃ (V : B.Etale) (f : V ⟶ U) (z : (lifts x).obj V),
      (lifts x).map f z = y ∧ IsAffine (overBase V).left := by
  let X := (overBase U).left
  let p := arrow x y (IsLocalRing.closedPoint Ω)
  let i := X.affineCover.f (X.affineCover.idx p)
  have h : Set.range (arrow x y) ⊆ Set.range i := by
    rintro _ ⟨t, rfl⟩
    have ht : t = IsLocalRing.closedPoint Ω := Subsingleton.elim (α := PrimeSpectrum Ω) _ _
    rw [ht]
    exact X.affineCover.covers p
  haveI : Etale (overBase U).hom := U.prop
  let V : B.Etale := MorphismProperty.Over.mk ⊤ (i ≫ (overBase U).hom)
    (inferInstanceAs (Etale (i ≫ (overBase U).hom)))
  let f : V ⟶ U := MorphismProperty.Over.homMk i rfl
  let z := liftTo x V (IsOpenImmersion.lift i (arrow x y) h) (by
    change _ ≫ i ≫ (overBase U).hom = x
    rw [← Category.assoc, IsOpenImmersion.lift_fac, arrow_comp])
  refine ⟨V, f, z, ?_, Scheme.isAffine_affineCover X _⟩
  apply ULift.ext
  apply Over.OverMorphism.ext
  exact IsOpenImmersion.lift_fac i (arrow x y) h

/-- 補題D.1 の近傍のうち、元のスキームに mathlib のアフィン性を課したもの。 -/
abbrev affineNeighborhood : ObjectProperty (lifts x).Elements :=
  fun U => IsAffine (overBase U.1).left

/-- 補題D.1 のアフィン開への細分を幾何点の持ち上げの圏での射として与える。 -/
theorem exists_affine_refinement (W : (lifts x).Elements) :
    ∃ V, Nonempty ((affineNeighborhood x).ι.obj V ⟶ W) := by
  obtain ⟨U, y⟩ := W
  obtain ⟨V, f, z, hz, hV⟩ := exists_affine x y
  exact ⟨⟨⟨V, z⟩, hV⟩, ⟨⟨f, hz⟩⟩⟩

/-- 補題D.1 のアフィン近傍だけで共通細分と平行射の等化が取れる。
すべての近傍で得た細分をさらにアフィン開に制限する。 -/
theorem affineNeighborhood_cofiltered : IsCofiltered (affineNeighborhood x).FullSubcategory := by
  haveI := cofiltered x
  exact IsCofiltered.of_exists_of_isCofiltered_of_fullyFaithful
    (affineNeighborhood x).ι (exists_affine_refinement x)

/-- 補題D.1 のアフィン近傍の充満部分圏からの包含は始関手になる。
近傍の余フィルター性は `cofiltered`、細分の存在は `exists_affine_refinement` による。 -/
theorem affineNeighborhood_initial : (affineNeighborhood x).ι.Initial := by
  haveI := cofiltered x
  exact Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful
    (affineNeighborhood x).ι (exists_affine_refinement x)

/-- 補題D.1 の厳密局所環の余極限をアフィン近傍の座標環で計算できる。
体の分離閉性は `point` が小 étale site の点となるために使う。 -/
def affineIsColimit [IsSepClosed Ω] :
    IsColimit ((colimit.cocone ((CategoryOfElements.π (point x).fiber).op ⋙ rings B)).whisker
      (affineNeighborhood x).ι.op) := by
  haveI := affineNeighborhood_initial x
  have hc := colimit.isColimit ((CategoryOfElements.π (point x).fiber).op ⋙ rings B)
  exact (Functor.Final.isColimitWhiskerEquiv _ _).symm hc

/-- 補題D.1 の厳密局所環の任意の元は、アフィン近傍の関数の芽として表せる。
分離閉体上の点の余極限表示 `exists_section` とアフィン細分を用いる。 -/
theorem exists_affine_section [IsSepClosed Ω] (s : strictRing x) :
    ∃ (U : B.Etale) (y : (lifts x).obj U) (a : functions U),
      sectionGerm x y a = s ∧ IsAffine (overBase U).left := by
  obtain ⟨U, y, a, rfl⟩ := exists_section x s
  obtain ⟨V, f, z, rfl, hV⟩ := exists_affine x y
  refine ⟨V, z, res f a, ?_, hV⟩
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    ((point x).toPresheafFiber_w f z (rings B))) (ULift.up a)

end SHIGURE.SmallEtale
