import Formal.SHIGURE.Part5.Diagnostics.ConeProduct

/-!
# 定理16.24　比較錐の二座標への写像

## Implementation notes

錐の二座標の順序と符号は §16.2 の prodEquiv に固定する。連鎖条件には比較の正方形が必要なので、二座標の線形写像をまず複体の射に持ち上げる。
-/

open CategoryTheory HomologicalComplex CochainComplex
universe r u
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {Λ : Type r} [CommRing Λ] {C D E F : CochainComplex (ModuleCat.{u} Λ) ℤ}
    {a : C ⟶ D} {b : E ⟶ F}

/-- 定理16.24 の可換正方形から得る写像錐の射。 -/
def coneMap (f : C ⟶ E) (g : D ⟶ F) (h : a ≫ g = f ≫ b) :
    mappingCone a ⟶ mappingCone b where
  f n := ModuleCat.ofHom ((Cone.prodEquiv b n).symm.toLinearMap.comp
    (((g.f n).hom.prodMap (f.f (n+1)).hom).comp (Cone.prodEquiv a n).toLinearMap))
  comm' n m hnm := by
    change n + 1 = m at hnm
    subst m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (Cone.prodEquiv b (n+1)).injective
    symm
    change Cone.prodEquiv b (n+1) ((Cone.prodEquiv b (n+1)).symm _) =
      Cone.prodEquiv b (n+1) ((mappingCone b).d n (n+1) ((Cone.prodEquiv b n).symm _))
    simp only [LinearEquiv.apply_symm_apply,Cone.prodEquiv_d, LinearMap.comp_apply,
      LinearMap.prodMap_apply, LinearEquiv.coe_coe]
    erw [Cone.prodEquiv_d a, map_add, map_neg]
    have hc := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h (n+1)) (Cone.prodEquiv a n x).2
    have hf := ConcreteCategory.congr_hom (f.comm (n+1) (n+1+1)) (Cone.prodEquiv a n x).2
    have hg := ConcreteCategory.congr_hom (g.comm n (n+1)) (Cone.prodEquiv a n x).1
    exact Prod.ext (congrArg₂ (fun v w : F.X (n+1) => v + w) hg.symm hc)
      (congrArg Neg.neg hf.symm)

/-- 定理16.24 の錐の射は細側の写像と一つ上の次数の粗側の写像を使う。 -/
theorem coneMap_apply (f : C ⟶ E) (g : D ⟶ F) (h : a ≫ g = f ≫ b) (n : ℤ)
    (z : (mappingCone a).X n) :
    Cone.prodEquiv b n ((coneMap f g h).f n z) =
      (g.f n (Cone.prodEquiv a n z).1, f.f (n+1) (Cone.prodEquiv a n z).2) :=
  (Cone.prodEquiv b n).apply_symm_apply _

end SHIGURE.Diagnostic.Gluing
