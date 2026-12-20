import Formal.SHIGURE.Part5.Spectral.TestCoverage
import Formal.SHIGURE.Part2.Schemes.StackCartesianArrows

/-!
# 定理D.8・16.32　任意の étale 試験射族による被覆

## Implementation notes

各試験射のファイバー成分を垂直同型として取り出す。前合成で始域が変わるため、
標準射の族との比較は生成した篩で行う。添字の宇宙を制限せず、各点を覆う射を
一つ選んで基底の点で添字付けた族に `coverage` を適用する。
-/

open CategoryTheory CategoryTheory.Pseudofunctor AlgebraicGeometry
open SHIGURE.StackGeometry SHIGURE.SmallEtale
noncomputable section
universe u v
namespace SHIGURE.Diagnostic.Tests

variable {G : SchemePF.{u}} {P : ObjectProperty (CoGrothendieck G)}
  (stable : ∀ (T : P.FullSubcategory) (U : T.obj.base.Etale),
    P (CoGrothendieck.domainCartesianLift T.obj.fiber (overBase U).hom))
  (hG : ∀ X, IsGroupoid (Fiber G X))
  {T Z : P.FullSubcategory}

include hG

/-- 定理D.8 の標準射の API。滑らかな試験の étale 制限が存在し、商の各ファイバーが
亜群であることから、étale 試験射を垂直同型と標準射の合成に分解する。 -/
theorem exists_vertical_iso (f : Z ⟶ T) (hf : Etale f.hom.base) :
    let U : T.obj.base.Etale := MorphismProperty.Over.mk ⊤ f.hom.base hf
    ∃ e : Z ≅ restrict stable T U,
      e.hom.hom.base = 𝟙 Z.obj.base ∧ e.hom ≫ arrow stable T U = f := by
  intro U
  haveI : IsIso f.hom.fiber := by
    letI := hG Z.obj.base
    infer_instance
  let e : Z ≅ restrict stable T U :=
    P.isoMk ((CoGrothendieck.ι G Z.obj.base).mapIso (asIso f.hom.fiber))
  refine ⟨e, rfl, ?_⟩
  apply ObjectProperty.hom_ext
  exact SchemeDescent.vertical_cartesianLift G f.hom.base T.obj.fiber f.hom.fiber

/-- 定理D.8 の篩の API。商のファイバーの亜群性と étale 制限の安定性を用い、
試験射の篩への所属をその基底射の標準的な持ち上げに帰着する。 -/
theorem mem_iff_arrow_mem (S : Sieve T) (f : Z ⟶ T) (hf : Etale f.hom.base) :
    S f ↔ S (arrow stable T (MorphismProperty.Over.mk ⊤ f.hom.base hf)) := by
  obtain ⟨e, _, fac⟩ := exists_vertical_iso stable hG f hf
  exact (iff_of_eq (congrArg (fun p : Z ⟶ T => S p) fac.symm)).trans
    (Sieve.comp_mem_iff e.hom _ S)

variable {I : Type v} {D : I → P.FullSubcategory}
  (f : ∀ i, D i ⟶ T) (hf : ∀ i, Etale (f i).hom.base)

/-- 定理D.8 の被覆を比較する API。商の亜群性により、任意の étale 試験射族と
同じ基底射を持つ標準的な制限の族が生成する篩は等しい。 -/
theorem ofArrows_eq_ofArrows_arrow :
    let U : I → T.obj.base.Etale := fun i => MorphismProperty.Over.mk ⊤ (f i).hom.base (hf i)
    Sieve.ofArrows D f =
      Sieve.ofArrows (fun i => restrict stable T (U i)) (fun i => arrow stable T (U i)) := by
  intro U
  apply le_antisymm
  · refine (Sieve.generate_le_iff _ _).mpr (Presieve.ofArrows_le_iff.mpr fun i => ?_)
    exact (mem_iff_arrow_mem stable hG _ (f i) (hf i)).mpr (Sieve.ofArrows_mk _ _ i)
  · refine (Sieve.generate_le_iff _ _).mpr (Presieve.ofArrows_le_iff.mpr fun i => ?_)
    exact (mem_iff_arrow_mem stable hG _ (f i) (hf i)).mp (Sieve.ofArrows_mk D f i)

include hf in
/-- 定理D.8・16.32 の試験 site の被覆判定。各ファイバーの亜群性と滑らかな試験の
étale 制限の安定性のもとで、本文の基底上で全点を覆う任意の étale 射族を扱う。 -/
theorem ofArrows_mem_topology (hs : ∀ x : T.obj.base, ∃ i y, (f i).hom.base y = x) :
    Sieve.ofArrows D f ∈ topology stable T := by
  choose i y hy using hs
  let U (x : T.obj.base) : T.obj.base.Etale :=
    MorphismProperty.Over.mk ⊤ (f (i x)).hom.base (hf (i x))
  have hU : ∀ x : T.obj.base, ∃ j z, (overBase (U j)).hom z = x := fun x => ⟨x, y x, hy x⟩
  refine (coverage stable).mem_toGrothendieck_sieves_of_superset ?_ (family_mem stable T U hU)
  rintro _ _ ⟨x⟩
  exact (mem_iff_arrow_mem stable hG _ (f (i x)) (hf (i x))).mp (Sieve.ofArrows_mk D f (i x))

end SHIGURE.Diagnostic.Tests
