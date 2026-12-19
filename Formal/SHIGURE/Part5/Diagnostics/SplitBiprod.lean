import Formal.SHIGURE.Part5.Diagnostics.SplitRow

/-!
# 定理16.25　両領域のコホモロジーの直和と Law 値成分

## Implementation notes

式(16.24b) の局所項では、`Area.localSelect` が各領域の射影の直和を使う。
二領域の直和を別の積に移すと各射影との整合性を改めて示す必要があるため、
`biprod` の射影と包含で元を分解し、各領域で独立に復元する。
有限ラベル族の直和を座標の積で表した後の議論は、任意の添字で成り立つ。
-/

open CategoryTheory CategoryTheory.Limits

universe u

namespace SHIGURE.Diagnostic.Gluing

variable {I : Type*} {k : Type*} [Field k] {A B : ModuleCat.{u} k}
    {C D : I → ModuleCat.{u} k}

/-- 定理16.25 の局所項の分解用。式(16.24b) の二つの加群を任意に取り、
直和の恒等射を元に適用する。 -/
private theorem biprod_reconstruct (x : (A ⊞ B : ModuleCat.{u} k)) :
    (biprod.inl : A ⟶ A ⊞ B) ((biprod.fst : A ⊞ B ⟶ A) x) +
    (biprod.inr : B ⟶ A ⊞ B) ((biprod.snd : A ⊞ B ⟶ B) x) = x :=
  ConcreteCategory.congr_hom (biprod.total (X := A) (Y := B)) x

/-- 定理16.25 の成分別適用を支える `Area.localSelect` の補題。
体は §16.9 の係数体。式(16.24b) の各領域のコホモロジーとそのラベル射影を
任意の加群と射に一般化する。二つの全単射性は有限ラベル族では各領域の
`Area.coord_bijective` から得る。 -/
theorem biprod_pi_bijective (f : ∀ i, A ⟶ C i) (g : ∀ i, B ⟶ D i)
    (hf : Function.Bijective (LinearMap.pi fun i => (f i).hom))
    (hg : Function.Bijective (LinearMap.pi fun i => (g i).hom)) :
    Function.Bijective (LinearMap.pi fun i => (biprod.map (f i) (g i)).hom) := by
  constructor
  · intro x y h
    have he (i : I) : biprod.map (f i) (g i) x = biprod.map (f i) (g i) y := congrFun h i
    have ha : (biprod.fst : A ⊞ B ⟶ A) x = (biprod.fst : A ⊞ B ⟶ A) y := by
      apply hf.1
      funext i
      change f i ((biprod.fst : A ⊞ B ⟶ A) x) = f i ((biprod.fst : A ⊞ B ⟶ A) y)
      rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← biprod.map_fst (f i) (g i),
        ModuleCat.comp_apply, ModuleCat.comp_apply, he]
    have hb : (biprod.snd : A ⊞ B ⟶ B) x = (biprod.snd : A ⊞ B ⟶ B) y := by
      apply hg.1
      funext i
      change g i ((biprod.snd : A ⊞ B ⟶ B) x) = g i ((biprod.snd : A ⊞ B ⟶ B) y)
      rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← biprod.map_snd (f i) (g i),
        ModuleCat.comp_apply, ModuleCat.comp_apply, he]
    rw [← biprod_reconstruct x, ha, hb, biprod_reconstruct]
  · intro z
    obtain ⟨a, ha⟩ := hf.2 fun i => (biprod.fst : C i ⊞ D i ⟶ C i) (z i)
    obtain ⟨b, hb⟩ := hg.2 fun i => (biprod.snd : C i ⊞ D i ⟶ D i) (z i)
    refine ⟨(biprod.inl : A ⟶ A ⊞ B) a + (biprod.inr : B ⟶ A ⊞ B) b, ?_⟩
    funext i
    have ea : f i a = (biprod.fst : C i ⊞ D i ⟶ C i) (z i) := congrFun ha i
    have eb : g i b = (biprod.snd : C i ⊞ D i ⟶ D i) (z i) := congrFun hb i
    change biprod.map (f i) (g i)
      ((biprod.inl : A ⟶ A ⊞ B) a + (biprod.inr : B ⟶ A ⊞ B) b) = z i
    rw [map_add, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, biprod.inl_map,
      biprod.inr_map, ModuleCat.comp_apply, ModuleCat.comp_apply, ea, eb, biprod_reconstruct]

end SHIGURE.Diagnostic.Gluing
