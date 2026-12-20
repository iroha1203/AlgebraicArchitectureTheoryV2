import Formal.SHIGURE.Part5.Spectral.TestCoverage
import Formal.SHIGURE.Part5.Geometry.EtaleCover
import Formal.SHIGURE.Part5.Geometry.EtalePointTest

/-!
# 定理D.8・16.32　各試験スキーム上の貼り合わせから試験圏の層条件へ

## Implementation notes

試験対象を恒等近傍に制限すると擬関手の単位同型が入る。そこで標準射の可逆性を
強い Cartesian 性から導き、この同型で貼り合わせを元の試験対象へ移す。
試験圏の整合族を小 étale site 上に制限する向きだけで足りるので、試験圏での
引き戻しの存在や制限関手によるその保存は仮定しない。任意の対象からの射に
対する層条件を使うことで、係数圏の忘却関手に関する条件も不要になる。
-/

open CategoryTheory CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

/-- 定理D.8 の貼り合わせの補助。局所の被覆族と試験圏の被覆族が関手と終域の
同型で対応する場合、前者の層条件から後者の整合族を一意に貼り合わせる。 -/
private theorem isSheafFor_of_local {C D : Type*} [Category* C] [Category* D]
    (j : C ⥤ D) (Q : Dᵒᵖ ⥤ Type*) {S : C} {Y : D} (a : j.obj S ⟶ Y) [IsIso a]
    {I : Type*} {U : I → C} (f : ∀ i, U i ⟶ S) (g : ∀ i, j.obj (U i) ⟶ Y)
    (w : ∀ i, j.map (f i) ≫ a = g i)
    (h : Presieve.IsSheafFor (j.op ⋙ Q) (Presieve.ofArrows _ f)) :
    Presieve.IsSheafFor Q (Presieve.ofArrows _ g) := by
  apply (Presieve.isSheafFor_arrows_iff _ _).mpr
  intro x hx
  have hc : Presieve.Arrows.Compatible (j.op ⋙ Q) f x := by
    intro i k Z p q e
    apply hx i k (j.obj Z) (j.map p) (j.map q)
    rw [← w i, ← w k, ← Category.assoc, ← Category.assoc, ← j.map_comp, ← j.map_comp, e]
  have hu := (Presieve.isSheafFor_arrows_iff _ _).mp h x hc
  refine ((asIso (Q.map a.op)).toEquiv.existsUnique_congr ?_).mpr hu
  intro t
  apply forall_congr'
  intro i
  change Q.map (g i).op t = x i ↔ Q.map (j.map (f i)).op (Q.map a.op t) = x i
  rw [← w, op_comp, FunctorToTypes.map_comp_apply]

variable {G : SchemePF.{u}} {P : ObjectProperty (CoGrothendieck G)}
  (stable : ∀ (Y : P.FullSubcategory) (U : Y.obj.base.Etale),
    P (CoGrothendieck.domainCartesianLift Y.obj.fiber (overBase U).hom))

/-- 定理D.8 の制限関手の API。恒等近傍への制限は元の試験対象と同型である。
標準射は恒等射上の強い Cartesian 射であり、ファイバーが亜群であるという仮定も要らない。 -/
theorem isIso_arrow_whole (Y : P.FullSubcategory) :
    IsIso (arrow stable Y (whole Y.obj.base)) := by
  letI := CoGrothendieck.isStronglyCartesian_homCartesianLift Y.obj.fiber (𝟙 Y.obj.base)
  letI : IsIso (P.ι.map (arrow stable Y (whole Y.obj.base))) :=
    Functor.IsStronglyCartesian.isIso_of_base_isIso (CoGrothendieck.forget G)
      (𝟙 Y.obj.base) (CoGrothendieck.cartesianLift Y.obj.fiber (𝟙 Y.obj.base))
  exact isIso_of_reflects_iso _ P.ι

/-- 定理D.8・16.32 の層条件を与える API。試験対象の étale 制限に対する閉性
`stable` と各試験スキームの小 étale site 上の層条件から、被覆で生成した位相に
関する層条件を得る。構成D.7 では局所の層条件は定数層の順像との同型から従う。 -/
theorem isSheaf_of_localSite {A : Type*} [Category* A] (F : P.FullSubcategoryᵒᵖ ⥤ A)
    (hF : ∀ Y : P.FullSubcategory, Presheaf.IsSheaf Y.obj.base.smallEtaleTopology
      ((localSite stable Y).op ⋙ F)) :
    Presheaf.IsSheaf (topology stable) F := by
  intro E
  apply (Presieve.isSheaf_coverage (coverage stable) _).mpr
  rintro Y R ⟨I, U, hU, rfl⟩
  let f (i : I) : U i ⟶ whole Y.obj.base :=
    MorphismProperty.Over.homMk (overBase (U i)).hom (Category.comp_id _)
  have hf : Sieve.ofArrows U f ∈ Y.obj.base.smallEtaleTopology (whole Y.obj.base) := by
    apply mem_smallEtaleTopology_of_surjective
    intro x
    obtain ⟨i, y, hy⟩ := hU x
    exact ⟨U i, f i, y, Sieve.ofArrows_mk U f i, hy⟩
  letI := isIso_arrow_whole stable Y
  exact isSheafFor_of_local (localSite stable Y) (F ⋙ coyoneda.obj (op E))
    (arrow stable Y (whole Y.obj.base)) f (fun i => arrow stable Y (U i))
    (fun i => along_arrow stable Y (f i))
    ((Presieve.isSheafFor_iff_generate _).mpr (hF Y E _ hf))

end SHIGURE.Diagnostic.Tests
