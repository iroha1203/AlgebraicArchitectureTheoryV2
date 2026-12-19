import Formal.SHIGURE.Part5.Geometry.EtaleLocalRing

/-!
# 補題D.1　基本開への細分と単元

## Implementation notes

余極限 `strictRing` の局所性を示すため、各近傍で単元を得る細分を構成する。
一般のスキーム上でも基本開の逆像は引き戻した切断の基本開である。
この性質で指定した点の持ち上げと単元性を同時に扱えるので、
アフィン表示を選んで座標環を局所化する必要がない。
-/

open CategoryTheory AlgebraicGeometry

noncomputable section
universe u

namespace SHIGURE.SmallEtale

/-- 補題D.1 の基本開への制限に使う補助補題。
任意の大域切断の基本開上での単元性を、各点の芽で判定する。 -/
private theorem isUnit_basicOpen_appTop (X : Scheme.{u}) (s : Γ(X, ⊤)) :
    IsUnit ((X.basicOpen s).ι.appTop s) := by
  let D := X.basicOpen s
  apply D.toScheme.toRingedSpace.isUnit_of_isUnit_germ ⊤ (D.ι.appTop s)
  intro p hp
  apply (D.toScheme.mem_basicOpen_top _ p).mp
  rw [← Scheme.preimage_basicOpen_top, D.ι_preimage_self]
  exact hp

variable {B : Scheme.{u}} {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ B)

/-- 補題D.1 の `evaluate` と `res` の補助補題。
本文の幾何点を通る étale 近傍と、指定した点で消えない関数を入力とする。
非零の値が単元であることには体の仮定だけを使う。 -/
theorem exists_unit {U : B.Etale} (y : (lifts x).obj U) (s : functions U)
    (h : evaluate x y s ≠ 0) :
    ∃ (V : B.Etale) (f : V ⟶ U) (z : (lifts x).obj V),
      (lifts x).map f z = y ∧ IsUnit (res f s) := by
  let D := (overBase U).left.basicOpen s
  have hs : IsUnit ((arrow x y).appTop s) := by
    let e := Scheme.ΓSpecIso (.of Ω)
    have hu := (isUnit_iff_ne_zero.mpr h).map e.inv.hom
    change IsUnit (e.inv (e.hom ((arrow x y).appTop s))) at hu
    rwa [Iso.hom_inv_id_apply] at hu
  have hr : Set.range (arrow x y) ⊆ Set.range D.ι := by
    rw [D.range_ι]
    rintro _ ⟨p, rfl⟩
    change p ∈ arrow x y ⁻¹ᵁ (overBase U).left.basicOpen s
    rw [Scheme.preimage_basicOpen_top, Scheme.basicOpen_of_isUnit _ hs]
    trivial
  let q := IsOpenImmersion.lift D.ι (arrow x y) hr
  have hq : q ≫ D.ι = arrow x y := IsOpenImmersion.lift_fac _ _ _
  letI : Etale (overBase U).hom := U.prop
  let V : B.Etale := MorphismProperty.Over.mk ⊤ (D.ι ≫ (overBase U).hom)
    (inferInstanceAs (Etale (D.ι ≫ (overBase U).hom)))
  let f : V ⟶ U := MorphismProperty.Over.homMk D.ι rfl
  have hx : q ≫ (overBase V).hom = x := by
    change q ≫ D.ι ≫ (overBase U).hom = x
    rw [← Category.assoc, hq, arrow_comp]
  refine ⟨V, f, liftTo x V q hx, ?_, isUnit_basicOpen_appTop _ s⟩
  apply ULift.ext
  apply Over.OverMorphism.ext
  exact hq

end SHIGURE.SmallEtale
