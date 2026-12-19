import Formal.SHIGURE.Part5.Geometry.EtaleLocally
import Formal.SHIGURE.Part5.Geometry.EtaleCover
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.PreservesSheafification

/-!
# 付録 D.1　定数前層の層化と局所定数関数の同定

## Implementation notes

局所定数切断の各値の逆像は開集合をなすため、小 étale site 上でその開集合に
制限できる。定数前層の切断を定数関数に送る自然変換が局所全単射であることを
示し、この写像の層化から同型を得る。空スキームでは定数関数の値を一意に
復元できないので、単射性にも被覆篩を使う。

係数の宇宙を基底に合わせて制限せず、係数と小 site の対象の両方を収める宇宙に
同値な site を取り、mathlib の層化と局所全単射による同型判定を移す。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
noncomputable section
universe u v
namespace SHIGURE.SmallEtale

variable (B : Scheme.{u}) (Λ : Type v)

/-- 付録 D.1 の集合版の定数前層から局所定数関数への射。
係数の宇宙を加群版と揃え、忘却時に同じ自然変換を使えるようにする。 -/
def constToLocallyConstant :
    (Functor.const B.Etaleᵒᵖ).obj (ULift.{u+1} Λ) ⟶
      locallyConstantPresheaf B (ULift.{u+1} Λ) where
  app _ := LocallyConstant.const _
  naturality _ _ _ := by funext x; rfl

/-- 付録 D.1 の定数切断の局所単射性。各点での評価で値を復元する。 -/
theorem constToLocallyConstant_isLocallyInjective :
    Presheaf.IsLocallyInjective B.smallEtaleTopology (constToLocallyConstant B Λ) where
  equalizerSieve_mem {U} s t e := by
    apply mem_smallEtaleTopology_of_surjective
    intro p
    refine ⟨U.unop, 𝟙 _, p, ?_, rfl⟩
    exact congrArg (fun f : LocallyConstant (overBase U.unop).left (ULift.{u+1} Λ) => f p) e

/-- 付録 D.1 の定数切断の局所全射性。局所定数性から各点を含む開近傍を得る。 -/
theorem constToLocallyConstant_isLocallySurjective :
    Presheaf.IsLocallySurjective B.smallEtaleTopology (constToLocallyConstant B Λ) where
  imageSieve_mem {U} s := by
    apply mem_smallEtaleTopology_of_surjective
    intro p
    change LocallyConstant (overBase U).left (ULift.{u+1} Λ) at s
    let D : (overBase U).left.Opens := ⟨{q | s q = s p}, s.isLocallyConstant.isOpen_fiber _⟩
    letI : Etale (overBase U).hom := U.prop
    let V : B.Etale := MorphismProperty.Over.mk ⊤ (D.ι ≫ (overBase U).hom)
      (show Etale _ by infer_instance)
    let i : V ⟶ U := MorphismProperty.Over.homMk D.ι rfl
    refine ⟨V, i, (⟨p, rfl⟩ : D), ⟨s p, ?_⟩, rfl⟩
    apply LocallyConstant.ext
    intro q
    exact q.property.symm

section

variable {C A : Type*} [Category* C] [Category* A] {J : GrothendieckTopology C}
    [HasWeakSheafify J A] {P : Cᵒᵖ ⥤ A} {F : Sheaf J A}

/-- 付録 D.1 の両同定で使う補題。層化で可逆になる射と、層の再層化の同型を合成する。 -/
private def comparison (f : P ⟶ F.val) (h : J.W f) :
    (presheafToSheaf J A).obj P ≅ F :=
  haveI := (J.W_iff f).mp h
  asIso ((presheafToSheaf J A).map f) ≪≫ (sheafificationIso F).symm

/-- 付録 D.1 の同定が与えられた前層の射を延長すること。層化の自然性を使う。 -/
private theorem comparison_fac (f : P ⟶ F.val) (h : J.W f) :
    toSheafify J P ≫ (comparison f h).hom.val = f := by
  change toSheafify J P ≫ sheafifyMap J f ≫ (isoSheafify J F.cond).inv = _
  rw [← Category.assoc, ← toSheafify_naturality, Category.assoc,
    ← isoSheafify_hom J F.cond, Iso.hom_inv_id, Category.comp_id]

end

/-- 付録 D.1 の集合値の定数前層を層化すると局所定数関数の層が得られる。
層化の存在は集合の極限・余極限から従う。 -/
def constantSheafIso :
    (constantSheaf B.smallEtaleTopology (Type (max (u+1) v))).obj (ULift.{u+1} Λ) ≅
      locallyConstantSheaf B (ULift.{u+1} Λ) := by
  letI : B.smallEtaleTopology.WEqualsLocallyBijective (Type (max (u+1) v)) := by
    apply GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{u, max (u+1) v,
      u+1, _, max (u+1) v}
  apply comparison (constToLocallyConstant B Λ)
  exact (B.smallEtaleTopology.W_iff_isLocallyBijective _).mpr
    ⟨constToLocallyConstant_isLocallyInjective B Λ, constToLocallyConstant_isLocallySurjective B Λ⟩

/-- 付録 D.1 の集合版の同定の計算則。定数前層の切断を同じ値の定数関数に送る。 -/
theorem constantSheafIso_fac :
    toSheafify B.smallEtaleTopology ((Functor.const B.Etaleᵒᵖ).obj (ULift.{u+1} Λ)) ≫
      (constantSheafIso B Λ).hom.val = constToLocallyConstant B Λ := by
  exact comparison_fac _ _

variable [Ring Λ]

/-- 付録 D.1 の診断係数環の定数前層から局所定数関数の加群への自然変換。 -/
def constToLocallyConstantModule :
    (Functor.const B.Etaleᵒᵖ).obj (ModuleCat.of Λ (ULift.{u+1} Λ)) ⟶
      locallyConstantModulePresheaf B Λ where
  app _ := ModuleCat.ofHom (LocallyConstant.constₗ Λ)
  naturality _ _ _ := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fun _ => rfl)

/-- 付録 D.1 の加群値の定数切断の局所単射性。忘却した射は集合版に一致する。 -/
theorem constToLocallyConstantModule_isLocallyInjective :
    Presheaf.IsLocallyInjective B.smallEtaleTopology (constToLocallyConstantModule B Λ) :=
  (Presheaf.isLocallyInjective_forget_iff _ _).mp
    (constToLocallyConstant_isLocallyInjective B Λ)

/-- 付録 D.1 の加群値の定数切断の局所全射性。忘却した射は集合版に一致する。 -/
theorem constToLocallyConstantModule_isLocallySurjective :
    Presheaf.IsLocallySurjective B.smallEtaleTopology (constToLocallyConstantModule B Λ) :=
  (Presheaf.isLocallySurjective_iff_whisker_forget _ _).mpr
    (constToLocallyConstant_isLocallySurjective B Λ)

attribute [local instance] forget_preservesFilteredColimits

/-- 付録 D.1 の任意の係数環に使う層化。小 site との同値と加群の余極限から得る。 -/
theorem hasSheafifyModule :
    HasSheafify B.smallEtaleTopology (ModuleCat.{max (u+1) v} Λ) := by
  apply hasSheafifyEssentiallySmallSite.{u, max (u+1) v, u+1, _, max (u+1) v}

/-- 付録 D.1 の診断係数加群では、局所全単射性で層化後の同型性を判定できる。
係数の宇宙を含む同値な site 上での判定を移す。 -/
theorem moduleWEqualsLocallyBijective :
    B.smallEtaleTopology.WEqualsLocallyBijective (ModuleCat.{max (u+1) v} Λ) := by
  apply GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{u, max (u+1) v,
    u+1, _, max (u+1) v}

attribute [local instance] hasSheafifyModule moduleWEqualsLocallyBijective

/-- 付録 D.1 の加群値の定数前層の層化と局所定数関数の層の同型。
仮定は本文の基底と係数環で、同型性は局所全単射性から従う。 -/
def constantModuleSheafIso :
    (constantSheaf B.smallEtaleTopology (ModuleCat.{max (u+1) v} Λ)).obj
      (ModuleCat.of Λ (ULift.{u+1} Λ)) ≅ locallyConstantModuleSheaf B Λ := by
  apply comparison (constToLocallyConstantModule B Λ)
  exact (B.smallEtaleTopology.W_iff_isLocallyBijective _).mpr
    ⟨constToLocallyConstantModule_isLocallyInjective B Λ,
      constToLocallyConstantModule_isLocallySurjective B Λ⟩

/-- 付録 D.1 の加群版の同定の計算則。係数環の元は同じ値の定数関数に移る。 -/
theorem constantModuleSheafIso_fac :
    toSheafify B.smallEtaleTopology
      ((Functor.const B.Etaleᵒᵖ).obj (ModuleCat.of Λ (ULift.{u+1} Λ))) ≫
      (constantModuleSheafIso B Λ).hom.val = constToLocallyConstantModule B Λ := by
  exact comparison_fac _ _

end SHIGURE.SmallEtale
