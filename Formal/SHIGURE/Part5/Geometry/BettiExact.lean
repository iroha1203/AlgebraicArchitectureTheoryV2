import Formal.SHIGURE.Part5.Geometry.BettiStalk
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Topology.Sheaves.Skyscraper

/-!
# 補題D.4　加群層の茎とコホモロジー

## Implementation notes

導来圏で選んだ局所自由表示を茎に移すため、茎の関手の完全性を示す。
前層の茎は近傍に沿うフィルター余極限で有限極限を保つ。層の余極限には層化が
入るため、切断ごとの余極限としては扱えない。層化の単位が茎で同型になることから
余極限の保存を直接導き、局所環上の加群からアーベル群への忘却関手で反映する。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section
universe u
namespace SHIGURE.Diagnostic.Betti

/-- 補題D.4 の茎の API。アーベル群の前層と点について、摩天楼層との随伴で
層化の単位が茎で同型になる。位相空間以外の仮定は要しない。 -/
private theorem stalk_toSheafify_isIso {S : TopCat.{u}} (x : S) (P : S.Presheaf Ab.{u}) :
    IsIso ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map
      (toSheafify (Opens.grothendieckTopology S) P)) := by
  classical
  let a := sheafificationAdjunction (Opens.grothendieckTopology S) Ab.{u}
  let b := stalkSkyscraperSheafAdjunction (C := Ab.{u}) x
  let c := skyscraperPresheafStalkAdjunction (C := Ab.{u}) x
  let e := c.leftAdjointUniq (a.comp b)
  have eq : e.hom.app P =
      (TopCat.Presheaf.stalkFunctor Ab.{u} x).map (toSheafify (Opens.grothendieckTopology S) P) := by
    apply (c.homEquiv _ _).injective
    rw [Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.homEquiv_apply,
      Adjunction.comp_unit_app]
    exact c.unit.naturality (a.unit.app P)
  rw [← eq]
  infer_instance

/-- 補題D.4 の茎の API。前層の余極限を層化して計算する。随伴と余単位の
同型は加群層化から、単位の像の同型は `stalk_toSheafify_isIso` から得る。 -/
private theorem preservesColimits_of_inverts_unit
    {A B : Type (u + 1)} [Category.{u} A] [Category.{u} B] [HasColimits A]
    {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) [IsIso adj.counit]
    (G : A ⥤ Ab.{u}) [PreservesColimits G]
    (h : ∀ M, IsIso (G.map (adj.unit.app M))) :
    PreservesColimits (R ⋙ G) where
  preservesColimitsOfShape := {
    preservesColimit := by
      intro F
      haveI : IsIso (Functor.whiskerRight adj.unit G) := by
        apply +allowSynthFailures NatIso.isIso_of_isIso_app
        exact h
      let e : G ≅ L ⋙ R ⋙ G := asIso (Functor.whiskerRight adj.unit G)
      haveI : PreservesColimits L := adj.leftAdjoint_preservesColimits
      haveI : PreservesColimits (L ⋙ R ⋙ G) := preservesColimits_of_natIso e
      haveI : PreservesColimit (F ⋙ R ⋙ L) (R ⋙ G) :=
        preservesColimit_of_preserves_colimit_cocone
          (isColimitOfPreserves L (colimit.isColimit (F ⋙ R)))
          (isColimitOfPreserves (L ⋙ R ⋙ G) (colimit.isColimit (F ⋙ R)))
      exact preservesColimit_of_iso_diagram _ (Functor.isoWhiskerLeft F (asIso adj.counit)) }

variable {X : Scheme.{u}} (x : X)

/-- 補題D.4 の `moduleStalk` の API。任意の点で加群前層の層化をアーベル群の
層化に帰着し、茎の余極限保存を得る。 -/
private theorem abelianStalk_preservesColimits :
    PreservesColimits (Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} x) := by
  let a := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 X.ringCatSheaf.val)
  let G := PresheafOfModules.toPresheaf.{u} X.ringCatSheaf.val ⋙
    TopCat.Presheaf.stalkFunctor Ab.{u} x
  classical
  haveI : PreservesColimits G :=
    @comp_preservesColimits _ _ _ _ _ _ (PresheafOfModules.toPresheaf.{u} X.ringCatSheaf.val)
      (TopCat.Presheaf.stalkFunctor Ab.{u} x) inferInstance
      (skyscraperPresheafStalkAdjunction (C := Ab.{u}) x).leftAdjoint_preservesColimits
  exact preservesColimits_of_inverts_unit a G (fun M => stalk_toSheafify_isIso x M.presheaf)

/-- 補題D.4 の `moduleStalk` の API。任意の点の開近傍が余フィルター圏をなすため
アーベル群の茎で有限極限を計算できる。 -/
instance moduleStalk_preservesFiniteLimits : PreservesFiniteLimits (moduleStalk x) := by
  haveI : PreservesFiniteLimits (TopCat.Presheaf.stalkFunctor Ab.{u} x) := by
    unfold TopCat.Presheaf.stalkFunctor
    haveI : PreservesFiniteLimits ((Functor.whiskeringLeft _ _ Ab.{u}).obj
        (OpenNhds.inclusion x).op) := ⟨fun _ ↦ inferInstance⟩
    exact comp_preservesFiniteLimits _ _
  haveI : PreservesFiniteLimits (moduleStalk x ⋙ forget₂ _ Ab.{u}) :=
    comp_preservesFiniteLimits (Scheme.Modules.toPresheaf X) (TopCat.Presheaf.stalkFunctor Ab.{u} x)
  exact preservesFiniteLimits_of_reflects_of_preserves _ (forget₂ _ Ab.{u})

/-- 補題D.4 の `moduleStalk` の API。任意の点でアーベル群の茎の余極限保存を
局所環上の加群へ反映する。 -/
instance moduleStalk_preservesFiniteColimits : PreservesFiniteColimits (moduleStalk x) := by
  haveI : PreservesColimits (moduleStalk x ⋙ forget₂ _ Ab.{u}) :=
    abelianStalk_preservesColimits x
  exact preservesFiniteColimits_of_reflects_of_preserves _ (forget₂ _ Ab.{u})

/-- 補題D.4 の局所自由表示を茎に移すための完全性。スキームの任意の点で成立し、
複体の有界性も有限性も必要としない。 -/
instance moduleStalk_preservesHomology : (moduleStalk x).PreservesHomology := inferInstance

end SHIGURE.Diagnostic.Betti
