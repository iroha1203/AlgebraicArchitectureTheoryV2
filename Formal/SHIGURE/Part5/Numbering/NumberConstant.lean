import Formal.SHIGURE.Part5.Geometry.EtaleConstant

/-!
# 命題D.9・定理16.32　置換加群を係数に取れる小 étale 定数層

## Implementation notes

番号付け被覆上で根の各成分を同時に読むため、係数環 `Λ` を固定して
`M = E → Λ` を代入できる形にする。付録 D.1 の `constantModuleSheafIso` の
環に関数環を代入するとスカラーも関数環に変わり、順像の属する `ModuleCat Λ`
との比較にならない。そこで任意の `Λ` 加群に対して局所定数関数に点ごとの
加群構造を入れ、集合値の層条件と局所全単射性を再利用する。
`ULift` は付録 D.1 の順像と同じ宇宙で層化するために使う。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
noncomputable section
universe u
namespace SHIGURE.SmallEtale

variable (X : Scheme.{u}) (Λ : Type u) [Ring Λ] (M : Type u) [AddCommGroup M] [Module Λ M]

/-- 命題D.9 の番号付け後の切断に用いる前層。基底と診断係数環は任意で、
本文の置換加群を含む任意の加群に対して定める。 -/
abbrev locallyConstantModulePresheafOf : X.Etaleᵒᵖ ⥤ ModuleCat.{u+1} Λ where
  obj U := ModuleCat.of Λ (LocallyConstant (overBase U.unop).left (ULift.{u+1} M))
  map f := ModuleCat.ofHom (LocallyConstant.comapₗ Λ
    ⟨((Scheme.Etale.forget X).map f.unop).left, ((Scheme.Etale.forget X).map f.unop).left.continuous⟩)
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ => LocallyConstant.ext fun _ => rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => LocallyConstant.ext fun _ => rfl)

/-- 命題D.9 の加群値前層の層条件。付録 D.1 の集合値の貼り合わせと
加群の忘却関手の極限保存から得るので、基底の連結性は不要。 -/
theorem locallyConstantModulePresheafOf_isSheaf :
    Presheaf.IsSheaf X.smallEtaleTopology (locallyConstantModulePresheafOf X Λ M) := by
  letI : HasLimitsOfSize.{u, u+1} (ModuleCat.{u+1} Λ) :=
    ModuleCat.hasLimitsOfSize.{u, u+1, u+1, u}
  rw [Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget (ModuleCat Λ))]
  exact locallyConstantPresheaf_isSheaf X (ULift.{u+1} M)

/-- 命題D.9 の置換加群に適用する局所定数関数の層。層条件は上の補題で解消する。 -/
def locallyConstantModuleSheafOf : Sheaf X.smallEtaleTopology (ModuleCat.{u+1} Λ) :=
  ⟨locallyConstantModulePresheafOf X Λ M, locallyConstantModulePresheafOf_isSheaf X Λ M⟩

/-- 命題D.9 の局所自明化で使う切断型の API。任意の étale 試験スキームで使える。 -/
theorem locallyConstantModuleSheafOf_obj (U : X.Etale) :
    (locallyConstantModuleSheafOf X Λ M).val.obj (op U) =
      ModuleCat.of Λ (LocallyConstant (overBase U).left (ULift.{u+1} M)) := rfl

/-- 命題D.9 の局所自明化の自然性を点ごとに検査する API。試験射に沿って値を読む。 -/
theorem locallyConstantModuleSheafOf_map_apply {U V : X.Etale} (f : U ⟶ V)
    (s : LocallyConstant (overBase V).left (ULift.{u+1} M)) (x : (overBase U).left) :
    (show LocallyConstant (overBase U).left (ULift.{u+1} M) from
      (locallyConstantModuleSheafOf X Λ M).val.map f.op s) x =
      s (((Scheme.Etale.forget X).map f).left x) := rfl

/-- 命題D.9 の定数層との比較に使う自然変換。任意の係数加群の元を定数関数に送る。 -/
def constToLocallyConstantModuleOf :
    (Functor.const X.Etaleᵒᵖ).obj (ModuleCat.of Λ (ULift.{u+1} M)) ⟶
      (locallyConstantModuleSheafOf X Λ M).val where
  app _ := ModuleCat.ofHom (LocallyConstant.constₗ Λ)
  naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

attribute [local instance] hasSheafifyModule moduleWEqualsLocallyBijective

/-- 命題D.9 の比較射の層化は可逆。局所全単射性は付録 D.1 の集合版で解消する。 -/
theorem constToLocallyConstantModuleOf_mem :
    X.smallEtaleTopology.W (constToLocallyConstantModuleOf X Λ M) := by
  apply (X.smallEtaleTopology.W_iff_isLocallyBijective _).mpr
  exact ⟨(Presheaf.isLocallyInjective_forget_iff _ _).mp
      (constToLocallyConstant_isLocallyInjective X M),
    (Presheaf.isLocallySurjective_iff_whisker_forget _ _).mpr
      (constToLocallyConstant_isLocallySurjective X M)⟩

/-- 命題D.9 の局所系の標準ファイバーに使う同型。任意の加群に対し、定数前層の
層化と局所定数関数の層を同定する。層化の存在は付録 D.1 による。 -/
def constantModuleSheafIsoOf :
    (constantSheaf X.smallEtaleTopology (ModuleCat.{u+1} Λ)).obj
      (ModuleCat.of Λ (ULift.{u+1} M)) ≅ locallyConstantModuleSheafOf X Λ M :=
  haveI := (X.smallEtaleTopology.W_iff _).mp (constToLocallyConstantModuleOf_mem X Λ M)
  asIso ((presheafToSheaf X.smallEtaleTopology _).map (constToLocallyConstantModuleOf X Λ M)) ≪≫
    (sheafificationIso (locallyConstantModuleSheafOf X Λ M)).symm

/-- 命題D.9 の同型の計算則。層化の自然性から定数前層上の射を復元する。 -/
theorem constantModuleSheafIsoOf_fac :
    toSheafify X.smallEtaleTopology
      ((Functor.const X.Etaleᵒᵖ).obj (ModuleCat.of Λ (ULift.{u+1} M))) ≫
      (constantModuleSheafIsoOf X Λ M).hom.val = constToLocallyConstantModuleOf X Λ M := by
  change _ ≫ sheafifyMap X.smallEtaleTopology (constToLocallyConstantModuleOf X Λ M) ≫
    (isoSheafify X.smallEtaleTopology (locallyConstantModuleSheafOf X Λ M).cond).inv = _
  rw [← Category.assoc, ← toSheafify_naturality, Category.assoc,
    ← isoSheafify_hom X.smallEtaleTopology (locallyConstantModuleSheafOf X Λ M).cond,
    Iso.hom_inv_id, Category.comp_id]

/-- 命題D.9 の比較同型の点ごとの評価 API。定数前層の任意の元は各試験点で
元の値に戻る。これは層化への写像との合成に対する計算則から従う。 -/
theorem constantModuleSheafIsoOf_apply (U : X.Etale) (m : ULift.{u+1} M) (x : (overBase U).left) :
    (show LocallyConstant (overBase U).left (ULift.{u+1} M) from
      (constantModuleSheafIsoOf X Λ M).hom.val.app (op U)
        ((toSheafify X.smallEtaleTopology
          ((Functor.const X.Etaleᵒᵖ).obj (ModuleCat.of Λ (ULift.{u+1} M)))).app (op U) m)) x = m := by
  have h := NatTrans.congr_app (constantModuleSheafIsoOf_fac X Λ M) (op U)
  exact congrArg (fun s : LocallyConstant (overBase U).left (ULift.{u+1} M) => s x)
    (ConcreteCategory.congr_hom h m)

end SHIGURE.SmallEtale
