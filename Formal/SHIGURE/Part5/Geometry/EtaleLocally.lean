import Formal.SHIGURE.Part5.Geometry.EtaleGerm
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Module.ULift
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# 付録 D.1　小 étale site の局所定数関数

## Implementation notes

有限根スキームの切断を各点で評価し、開閉集合の表示と照合できるように、
切断を台空間の局所定数関数として構成する。第 II 部の fppf 層
`StackQuantities.splitSetPresheaf` ではラベルの宇宙がスキームの台と共通である。
ここでは茎の余極限の宇宙でも係数を選べるよう、値域を独立の宇宙に取り、
小 étale site の被覆篩について直接貼り合わせを示す。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
noncomputable section
universe u v
namespace SHIGURE.SmallEtale

/-- 付録 D.1 の集合値の局所定数切断。本文の基底スキームと集合だけを指定する。 -/
abbrev locallyConstantPresheaf (B : Scheme.{u}) (Λ : Type v) : B.Etaleᵒᵖ ⥤ Type (max u v) where
  obj U := LocallyConstant (overBase U.unop).left Λ
  map f := LocallyConstant.comap ⟨((Scheme.Etale.forget B).map f.unop).left,
    ((Scheme.Etale.forget B).map f.unop).left.continuous⟩
  map_id _ := by funext s; apply LocallyConstant.ext; intro x; rfl
  map_comp _ _ := by funext s; apply LocallyConstant.ext; intro x; rfl

/-- 付録 D.1 の局所定数切断の制限を、スキームの射に沿う値の引き戻しで計算する。 -/
theorem locallyConstantPresheaf_map_apply {B : Scheme.{u}} {Λ : Type v}
    {U V : B.Etale} (f : U ⟶ V) (s : LocallyConstant (overBase V).left Λ)
    (x : (overBase U).left) :
    (locallyConstantPresheaf B Λ).map f.op s x = s (((Scheme.Etale.forget B).map f).left x) := rfl

/-- 付録 D.1 の貼り合わせに用いる補題。整合する族は被覆射と同じ像を持つ
点で一致する。片方の射の étale 性は被覆篩の点ごとの表示から得る。 -/
private theorem compatible_apply {B : Scheme.{u}} {Λ : Type v}
    {U V W : MorphismProperty.Over @Etale ⊤ B} {S : Sieve U}
    (s : S.arrows.FamilyOfElements (locallyConstantPresheaf B Λ)) (hs : s.Compatible)
    (f : V ⟶ U) (g : W ⟶ U) (hf : S f) (hg : S g) (he : Etale f.left)
    (x : V.left) (y : W.left) (h : f.left x = g.left y) :
    s f hf x = s g hg y := by
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := f.left) (g := g.left) x y h
  letI : Etale W.hom := W.prop
  let T : MorphismProperty.Over @Etale ⊤ B :=
    MorphismProperty.Over.mk ⊤ (pullback.snd f.left g.left ≫ W.hom) (by infer_instance)
  let a : T ⟶ V := MorphismProperty.Over.homMk (pullback.fst f.left g.left) (by
    change _ = pullback.snd f.left g.left ≫ W.hom
    rw [← MorphismProperty.Over.w f, ← MorphismProperty.Over.w g,
      ← Category.assoc, pullback.condition, Category.assoc])
  let b : T ⟶ W := MorphismProperty.Over.homMk (pullback.snd f.left g.left) rfl
  have e := hs a b hf hg (MorphismProperty.Over.Hom.ext pullback.condition)
  have e' := congrArg (fun t : LocallyConstant T.left Λ => t z) e
  change s f hf (pullback.fst f.left g.left z) = s g hg (pullback.snd f.left g.left z) at e'
  rwa [hz₁, hz₂] at e'

/-- 付録 D.1 の局所定数関数は任意の基底と集合で小 étale 被覆について降下する。
各点を覆う射が開写像であることは étale 性から従う。 -/
theorem locallyConstantPresheaf_isSheaf (B : Scheme.{u}) (Λ : Type v) :
    Presheaf.IsSheaf B.smallEtaleTopology (locallyConstantPresheaf B Λ) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro U S hS s hs
  change S ∈ B.smallGrothendieckTopology @Etale U at hS
  rw [Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology,
    Scheme.mem_toGrothendieck_smallPretopology] at hS
  choose V f y hf he hy using hS
  let t : (overBase U).left → Λ := fun x => s (f x) (hf x) (y x)
  have ht {W : MorphismProperty.Over @Etale ⊤ B} (g : W ⟶ U) (hg : S g) (w : W.left) :
      t (g.left w) = s g hg w :=
    compatible_apply s hs (f _) g (hf _) hg (he _) (y _) w (hy _)
  have hlc : IsLocallyConstant t := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    let v : LocallyConstant (V x).left Λ := s (f x) (hf x)
    letI : Etale (f x).left := he x
    refine ⟨_, (f x).left.isOpenMap _ (v.isLocallyConstant.isOpen_fiber (t x)), ?_, ?_⟩
    · exact ⟨y x, rfl, hy x⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact (ht _ (hf x) w).trans hw
  refine ⟨⟨t, hlc⟩, ?_, ?_⟩
  · intro W g hg
    exact LocallyConstant.ext (ht g hg)
  · intro r hr
    apply LocallyConstant.ext
    intro x
    have e := congrArg (fun z : LocallyConstant (V x).left Λ => z (y x)) (hr (f x) (hf x))
    change r ((f x).left (y x)) = t x at e
    rwa [hy x] at e

/-- 付録 D.1 の集合値の局所定数関数の層。層条件は上記の貼り合わせで得る。 -/
def locallyConstantSheaf (B : Scheme.{u}) (Λ : Type v) : Sheaf B.smallEtaleTopology (Type (max u v)) :=
  ⟨locallyConstantPresheaf B Λ, locallyConstantPresheaf_isSheaf B Λ⟩

/-- 付録 D.1 の係数環を持つ局所定数切断。茎の余極限を取る宇宙に値域を
`ULift` で移す。これにより忘却後の制限写像は集合版と定義的に一致する。 -/
abbrev locallyConstantModulePresheaf (B : Scheme.{u}) (Λ : Type v) [Ring Λ] :
    B.Etaleᵒᵖ ⥤ ModuleCat.{max (u+1) v} Λ where
  obj U := ModuleCat.of Λ (LocallyConstant (overBase U.unop).left (ULift.{u+1} Λ))
  map f := ModuleCat.ofHom (LocallyConstant.comapₗ Λ
    ⟨((Scheme.Etale.forget B).map f.unop).left, ((Scheme.Etale.forget B).map f.unop).left.continuous⟩)
  map_id _ := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fun _ => LocallyConstant.ext (fun _ => rfl))
  map_comp _ _ := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fun _ => LocallyConstant.ext (fun _ => rfl))

/-- 付録 D.1 の加群値切断の制限を集合版と照合する API。係数は任意の環でよい。 -/
theorem locallyConstantModulePresheaf_forget (B : Scheme.{u}) (Λ : Type v) [Ring Λ] :
    locallyConstantModulePresheaf B Λ ⋙ forget (ModuleCat Λ) =
    locallyConstantPresheaf B (ULift.{u+1} Λ) := rfl

/-- 付録 D.1 の係数環上の加群としての層条件。忘却関手が極限を保存し同型を反映するので、
集合値の貼り合わせから従う。 -/
theorem locallyConstantModulePresheaf_isSheaf (B : Scheme.{u}) (Λ : Type v) [Ring Λ] :
    Presheaf.IsSheaf B.smallEtaleTopology (locallyConstantModulePresheaf B Λ) := by
  letI : HasLimitsOfSize.{u, u+1} (ModuleCat.{max (u+1) v} Λ) :=
    ModuleCat.hasLimitsOfSize.{u, u+1, max (u+1) v, v}
  rw [Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget (ModuleCat Λ)),
    locallyConstantModulePresheaf_forget]
  exact locallyConstantPresheaf_isSheaf _ _

/-- 付録 D.1 の有限根スキームで用いる、診断係数環上の局所定数関数の層。 -/
def locallyConstantModuleSheaf (B : Scheme.{u}) (Λ : Type v) [Ring Λ] :
    Sheaf B.smallEtaleTopology (ModuleCat.{max (u+1) v} Λ) :=
  ⟨locallyConstantModulePresheaf B Λ, locallyConstantModulePresheaf_isSheaf B Λ⟩

end SHIGURE.SmallEtale
