import Formal.SHIGURE.Part5.Geometry.EtaleEvaluate

/-!
# 補題D.1　切断環上の étale 代数による近傍の細分

## Implementation notes

剰余体の有限分離拡大を扱う際に使う étale 代数 `D` から近傍を作る。
任意の近傍 `U` に対して大域切断環のスペクトルへの標準射に沿って
`Spec D` を引き戻す。これにより、アフィン近傍を取り直す際に必要となる
代数と指定した点の取り替えを省き、二つの射影で制限と評価を追跡できる。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat

noncomputable section
universe u

namespace SHIGURE.SmallEtale

/-- 補題D.1 の細分の第一射影に関する補助補題。
引き戻しの可換性から切断環上での制限との整合性を得る。 -/
private theorem refine_res {X V : Scheme.{u}} {D : CommRingCat.{u}} (a : Γ(X, ⊤) ⟶ D)
    (f : V ⟶ X) (g : V ⟶ Spec D) (h : f ≫ X.toSpecΓ = g ≫ Spec.map a) :
    a ≫ (Scheme.ΓSpecIso D).inv ≫ g.appTop = f.appTop := by
  rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop, ← h,
    Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Iso.inv_hom_id_assoc]

/-- 補題D.1 の細分の第二射影に関する補助補題。
射影後の点が `p` に由来するとき、切断をその点で評価すると `p` を復元する。 -/
private theorem refine_eval {V : Scheme.{u}} {D K : CommRingCat.{u}} (p : D ⟶ K)
    (q : Spec K ⟶ V) (g : V ⟶ Spec D) (h : q ≫ g = Spec.map p) :
    ((Scheme.ΓSpecIso D).inv ≫ g.appTop) ≫ q.appTop ≫ (Scheme.ΓSpecIso K).hom = p := by
  rw [Category.assoc, ← Category.assoc g.appTop, ← Scheme.Hom.comp_appTop, h,
    Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

variable {B : Scheme.{u}} {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ B)

/-- 補題D.1 の厳密局所環の剰余体の分離閉性に使う `evaluate` の補助補題。
本文の étale 近傍とその上の点を指定し、有限分離拡大を近傍に組み込む段階で
用いる étale 代数と評価の延長を入力にする。細分の étale 性は基底変更から従う。 -/
theorem exists_refinement {U : B.Etale} (y : (lifts x).obj U)
    (D : Type u) [CommRing D] [Algebra (functions U) D] [Algebra.Etale (functions U) D]
    (p : D →+* Ω) (hp : p.comp (algebraMap (functions U) D) = evaluate x y) :
    ∃ (V : B.Etale) (f : V ⟶ U) (z : (lifts x).obj V) (k : D →+* functions V),
      (lifts x).map f z = y ∧ k.comp (algebraMap (functions U) D) = res f ∧
        (evaluate x z).comp k = p := by
  let X := (overBase U).left
  let a : Γ(X, ⊤) ⟶ .of D := ofHom (algebraMap (functions U) D)
  have ha : a.hom.Etale := RingHom.etale_algebraMap.mpr ‹_›
  letI : Etale (Spec.map a) := HasRingHomProperty.Spec_iff.mpr ha
  let F := pullback.fst X.toSpecΓ (Spec.map a)
  let G := pullback.snd X.toSpecΓ (Spec.map a)
  have he : a ≫ ofHom p = (arrow x y).appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom :=
    CommRingCat.hom_ext hp
  have hc : arrow x y ≫ X.toSpecΓ = Spec.map (ofHom p) ≫ Spec.map a := by
    rw [← Spec.map_comp, he, Spec.map_comp, SpecMap_ΓSpecIso_hom, Scheme.toSpecΓ_naturality]
  let q := pullback.lift (arrow x y) (Spec.map (ofHom p)) hc
  have hF : q ≫ F = arrow x y := pullback.lift_fst _ _ _
  have hG : q ≫ G = Spec.map (ofHom p) := pullback.lift_snd _ _ _
  letI : Etale (overBase U).hom := U.prop
  let V : B.Etale := MorphismProperty.Over.mk ⊤ (F ≫ (overBase U).hom)
    (inferInstanceAs (Etale (F ≫ (overBase U).hom)))
  let f : V ⟶ U := MorphismProperty.Over.homMk F rfl
  have hx : q ≫ (overBase V).hom = x := by
    change q ≫ F ≫ (overBase U).hom = x
    rw [← Category.assoc, hF, arrow_comp]
  refine ⟨V, f, liftTo x V q hx, ((Scheme.ΓSpecIso (.of D)).inv ≫ G.appTop).hom, ?_, ?_, ?_⟩
  · apply ULift.ext
    apply Over.OverMorphism.ext
    exact hF
  · exact congrArg CommRingCat.Hom.hom (refine_res a F G pullback.condition)
  · exact congrArg CommRingCat.Hom.hom (refine_eval (ofHom p) q G hG)

end SHIGURE.SmallEtale
