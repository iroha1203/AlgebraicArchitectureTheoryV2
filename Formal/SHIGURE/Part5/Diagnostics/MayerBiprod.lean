import Formal.SHIGURE.Part5.Diagnostics.MayerCone
import Mathlib.Algebra.Homology.HomologicalComplexBiprod

/-!
# 定理16.24　比較錐の列の中項と二領域の錐の直和

## Implementation notes

式 (16.24a) の中項の比較は二つの比較の直和である。各領域への射影と各領域からの
包含を `coneMap` で錐の二座標に適用し、双積の普遍性で同型の両向きを構成する。
次数ごとの座標の並べ替えだけでは微分との可換性を別に確認する必要がある。
この構成では `coneMap` がその可換性を与える。

定理16.24 の二領域の比較を任意のコチェイン写像に一般化する。係数は定義16.1 の
可換環で十分で、双積は Mathlib の加群圏と複体のインスタンスから得る。
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex

noncomputable section

namespace SHIGURE.Diagnostic.Gluing

universe r u

variable {Λ : Type r} [CommRing Λ]
  {C D E F G H : CochainComplex (ModuleCat.{u} Λ) ℤ}

/-- 定理16.24 の `coneSum` の対角成分用。二つの比較正方形の合成が両側で恒等なら錐でも恒等。 -/
private theorem coneMap_comp_id {a : C ⟶ D} {b : E ⟶ F}
    {f : C ⟶ E} {g : D ⟶ F} {f' : E ⟶ C} {g' : F ⟶ D}
    {h : a ≫ g = f ≫ b} {h' : b ≫ g' = f' ≫ a} (hf : f ≫ f' = 𝟙 C) (hg : g ≫ g' = 𝟙 D) :
    coneMap f g h ≫ coneMap f' g' h' = 𝟙 (mappingCone a) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply (Cone.prodEquiv a n).injective
  change Cone.prodEquiv a n ((coneMap f' g' h').f n ((coneMap f g h).f n z)) = Cone.prodEquiv a n z
  rw [coneMap_apply, coneMap_apply]
  exact Prod.ext (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom hg n) _)
    (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom hf (n+1)) _)

/-- 定理16.24 の `coneSum` の非対角成分用。二つの比較正方形の合成が両側で零なら錐でも零。 -/
private theorem coneMap_comp_zero {a : C ⟶ D} {b : E ⟶ F} {c : G ⟶ H}
    {f : C ⟶ E} {g : D ⟶ F} {f' : E ⟶ G} {g' : F ⟶ H}
    {h : a ≫ g = f ≫ b} {h' : b ≫ g' = f' ≫ c} (hf : f ≫ f' = 0) (hg : g ≫ g' = 0) :
    coneMap f g h ≫ coneMap f' g' h' = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply (Cone.prodEquiv c n).injective
  change Cone.prodEquiv c n ((coneMap f' g' h').f n ((coneMap f g h).f n z)) = Cone.prodEquiv c n 0
  rw [coneMap_apply, coneMap_apply, map_zero]
  exact Prod.ext (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom hg n) _)
    (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom hf (n+1)) _)

variable (a : C ⟶ D) (b : E ⟶ F)

/-- 定理16.24 の式 (16.24a) の中項用。二領域の任意の比較の直和の錐を各比較の錐の直和に移す。 -/
def coneSum : mappingCone (biprod.map a b) ≅ mappingCone a ⊞ mappingCone b where
  hom := biprod.lift (coneMap biprod.fst biprod.fst (biprod.map_fst a b))
    (coneMap biprod.snd biprod.snd (biprod.map_snd a b))
  inv := biprod.desc (coneMap biprod.inl biprod.inl (biprod.inl_map a b).symm)
    (coneMap biprod.inr biprod.inr (biprod.inr_map a b).symm)
  hom_inv_id := by
    rw [biprod.lift_desc]
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply (Cone.prodEquiv (biprod.map a b) n).injective
    change Cone.prodEquiv (biprod.map a b) n
      ((coneMap biprod.inl biprod.inl (biprod.inl_map a b).symm).f n
        ((coneMap biprod.fst biprod.fst (biprod.map_fst a b)).f n z) +
       (coneMap biprod.inr biprod.inr (biprod.inr_map a b).symm).f n
        ((coneMap biprod.snd biprod.snd (biprod.map_snd a b)).f n z)) =
      Cone.prodEquiv (biprod.map a b) n z
    rw [map_add, coneMap_apply, coneMap_apply, coneMap_apply, coneMap_apply]
    exact Prod.ext (ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom (biprod.total (X := D) (Y := F)) n) _)
      (ConcreteCategory.congr_hom
        (HomologicalComplex.congr_hom (biprod.total (X := C) (Y := E)) (n+1)) _)
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp only [Category.comp_id, Category.assoc, biprod.lift_fst, biprod.lift_snd,
        biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.inl_fst, biprod.inl_snd,
        biprod.inr_fst, biprod.inr_snd]
    · exact coneMap_comp_id biprod.inl_fst biprod.inl_fst
    · exact coneMap_comp_zero biprod.inl_snd biprod.inl_snd
    · exact coneMap_comp_zero biprod.inr_fst biprod.inr_fst
    · exact coneMap_comp_id biprod.inr_snd biprod.inr_snd

/-- 定理16.24 の二領域の比較に対し、`coneSum` の左射影は両座標の左射影から得られる。 -/
theorem coneSum_hom_fst : (coneSum a b).hom ≫ biprod.fst =
    coneMap biprod.fst biprod.fst (biprod.map_fst a b) :=
  biprod.lift_fst _ _

/-- 定理16.24 の二領域の比較に対し、`coneSum` の右射影は両座標の右射影から得られる。 -/
theorem coneSum_hom_snd : (coneSum a b).hom ≫ biprod.snd =
    coneMap biprod.snd biprod.snd (biprod.map_snd a b) :=
  biprod.lift_snd _ _

/-- 定理16.24 の二領域の比較に対し、`coneSum` の逆射と左包含の合成を両座標で計算する。 -/
theorem inl_coneSum_inv : biprod.inl ≫ (coneSum a b).inv =
    coneMap biprod.inl biprod.inl (biprod.inl_map a b).symm :=
  biprod.inl_desc _ _

/-- 定理16.24 の二領域の比較に対し、`coneSum` の逆射と右包含の合成を両座標で計算する。 -/
theorem inr_coneSum_inv : biprod.inr ≫ (coneSum a b).inv =
    coneMap biprod.inr biprod.inr (biprod.inr_map a b).symm :=
  biprod.inr_desc _ _

end SHIGURE.Diagnostic.Gluing
