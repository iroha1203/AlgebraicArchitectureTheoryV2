import Formal.SHIGURE.Part5.Transport.PolynomialCharts
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationLocalDegree
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFramedMode

/-!
# 定理14.2　翻訳項の許容次数と局所表示からの降下

## Implementation notes

翻訳後の次数は第7章の普遍入力で検査する。構文から得る次数の上界だけでは
相殺で次数が下がる項を扱えないため、自由表示では項の係数から元の層の
操作を復元して逆向きを示す。大域化には各操作の入力と出力についての
次数の降下を使う。この段階では全 sort の同時自由化を必要としない。
-/

noncomputable section
universe u v
open AlgebraicGeometry CategoryTheory
namespace SHIGURE.Transport
open PolynomialRealizations SchemeDescent RealizationFamilies.Marked

variable {X : Scheme.{u}} {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  (i : Interpretation S T) (A : LocallyFreePolynomialModels X T)

/-- 定理14.2の次数判定は任意の fppf 被覆上で検査できる。
有限局所自由性は入力モデルの各担体の階数データから得る。 -/
theorem polynomial_degree_iff_cover (d : SheafPolynomialDegreeBounds S.signature)
    (cover : FppfCover.{u,v} X) :
    SheafTranslationDegreeAt i A d ↔
      ∀ j, SheafTranslationDegreeAt i (A.pullback (cover.f j)) d := by
  refine ⟨fun h j => h.pullback (cover.f j), fun h => ?_⟩
  apply (A.interpretationPullback_hasDegreeBounds_iff i d).1
  apply SheafPolynomialStructure.HasDegreeBounds.of_fppf_pullbacks
    (A.interpretationPullback i).str
    (fun s => ((A.interpretationPullback i).2.property.1 s).1) d cover
  intro j
  change (((A.interpretationPullback i).pullback (cover.f j)).str.HasDegreeBounds d)
  rw [LocallyFreePolynomialModels.pullback_interpretation]
  exact ((A.pullback (cover.f j)).interpretationPullback_hasDegreeBounds_iff i d).2 (h j)

/-- 定理14.2の次数つき大域モデル。各被覆片で許容される翻訳から、
任意の係数変更後にも同じ次数で項を解釈する大域モデルを一意に得る。 -/
theorem polynomial_bounded_descent (d : SheafPolynomialDegreeBounds S.signature)
    (cover : FppfCover.{u,v} X)
    (fits : ∀ j, SheafTranslationDegreeAt i (A.pullback (cover.f j)) d) :
    ∃! B : SheafPolynomialModel X S (A.1 ∘ i.onSort) d,
      B.str = (A.interpretationPullback i).str ∧
        ∀ (Y : Scheme.{u}) (f : Y ⟶ X), ∃ h : SheafTranslationDegreeAt i (A.pullback f) d,
          B.pullback f = (A.pullback f).boundedInterpretationPullback i d h := by
  have h := (polynomial_degree_iff_cover i A d cover).2 fits
  refine ⟨A.boundedInterpretationPullback i d h, ⟨rfl, ?_⟩, ?_⟩
  · intro Y f
    refine ⟨h.pullback f, SheafPolynomialModel.ext ?_⟩
    exact congrArg (fun M : LocallyFreePolynomialModels Y S => M.str)
      (LocallyFreePolynomialModels.pullback_interpretation f i A)
  · intro B hB
    exact SheafPolynomialModel.ext hB.1

/-- 定理14.2の局所自由表示。基底を任意に取り直した表示での項の次数が
許容されることと、元の層の翻訳項が同じ次数条件を満たすことは同値。 -/
theorem polynomial_degree_iff_chart [IsAffine X]
    (d : PrimitiveDegreeBounds S.signature) (e : PrimitiveDegreeBounds T.signature)
    (bounded : A.str.HasDegreeBounds e.toSheaf)
    (frame : ∀ t, freeModuleSheaf X (A.1 t) ≅ A.str.carrier t)
    (G : PolynomialBasisFamily Γ(X, ⊤) A.1) :
    SheafTranslationDegreeAt i A d.toSheaf ↔
      TranslationDegreeAt i
        ((SheafPolynomialModel.toChartNaturalModel e (A.toBounded e.toSheaf bounded) frame).changeBasis G) d := by
  rw [polynomial_translation_degree_basis_iff,
    ← NaturalModel.interpretationPullback_hasDegreeBounds_iff]
  constructor
  · intro h
    rw [← A.toChartNaturalModel_boundedInterpretationPullback i d e bounded h frame]
    exact SheafPolynomialModel.toChartNaturalModel_bounded d _ _
  · intro h
    apply (A.interpretationPullback_hasDegreeBounds_iff i d.toSheaf).1
    let M := A.toBounded e.toSheaf bounded
    let N := SheafPolynomialModel.toChartNaturalModel e M frame
    let L := N.interpretationPullback i
    let α (K : Type u) [CommRing K] [Algebra Γ(X, ⊤) K] :
        (A.interpretationPullback i).toModel (Spec (.of K))
            (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ K) ≅ L.evaluate K :=
      eqToIso (A.interpretationPullback_toModel i _ _) ≪≫
        i.pullback.mapIso (M.freeChartTestModelIso e frame K) ≪≫
          eqToIso (N.interpretationPullback_evaluate i K).symm
    have recover := NaturalStructure.toSheafOnCarriers_eq_of_chartMaps
      (A.1 ∘ i.onSort) L.val d h (A.interpretationPullback i).str
      (fun s => frame (i.onSort s)) (fun K _ _ => (α K).hom.hom) (by
        intro K _ _ s x
        simp only [α, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Model.comp_apply,
          Model.eqToHom_apply, Interpretation.pullback_map_apply, cast_eq]
        rfl)
    rw [← recover]
    exact NaturalStructure.toSheafOnCarriers_bounded _ L.val d h _ _

/-- 定理14.2の Law の局所判定。アフィンな各被覆片で係数変更後に翻訳した
モデルを全係数代数上で検査すると、元の翻訳モデル上の恒等式を反映する。 -/
theorem polynomial_law_iff_cover_algebras (cover : FppfCover.{u,v} X)
    [∀ j, IsAffine (cover.X j)] (E : ActualPolynomialEquation S.signature) :
    (∀ (Y : Scheme.{u}) (f : Y ⟶ X),
      E.toLaw.Holds ((A.interpretationPullback i).str.toStructure Y f)) ↔
      ∀ j (K : Type u) [CommRing K] [Algebra Γ(cover.X j, ⊤) K],
        E.toLaw.Holds (((A.pullback (cover.f j)).interpretationPullback i).str.toStructure
          (Spec (.of K)) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (cover.X j)⟩ K)) := by
  let B := A.interpretationPullback i
  rw [B.str.equation_holds_iff_fppf (fun s => (B.2.property.1 s).1.quasiCoherent) cover E]
  apply forall_congr'
  intro j
  rw [← LocallyFreePolynomialModels.pullback_interpretation,
    ← SheafPolynomialStructure.equation_holds_iff_chartAlgebras]
  constructor
  · intro h Y g
    exact Structure.law_holds_of_iso (B.str.pullbackTestStructureIso (cover.f j) Y g).symm
      (h Y g)
  · intro h Y g
    exact Structure.law_holds_of_iso (B.str.pullbackTestStructureIso (cover.f j) Y g)
      (h Y g)

/-- 定理14.2の環射による係数変更を、実際に引き戻した担体上の基底で読む。
翻訳元側の線形代入と環射を各係数に施せば、同じ多項式族を復元できる。 -/
theorem polynomial_spec_chart_coefficients {R R' : Type u} [CommRing R] [CommRing R']
    (M : LocallyFreePolynomialModels (Spec (.of R)) T)
    (d : PrimitiveDegreeBounds S.signature) (e : PrimitiveDegreeBounds T.signature)
    (bounded : M.str.HasDegreeBounds e.toSheaf) (fits : SheafTranslationDegreeAt i M d.toSheaf)
    (frame : ∀ t, freeModuleSheaf (Spec (.of R)) (M.1 t) ≅ M.str.carrier t)
    (G : PolynomialBasisFamily R M.1) (b : R →+* R') :
    let f := Spec.map (CommRingCat.ofHom b)
    let N := SheafPolynomialModel.toSpecNaturalModel e
      ((M.toBounded e.toSheaf bounded).pullback f) (canonicalPulledFrame M.1 M.str.carrier frame f)
    let L := SheafPolynomialModel.toSpecNaturalModel d
      (M.boundedInterpretationPullback i d.toSheaf fits) (fun s => frame (i.onSort s))
    ((N.changeBasis (PolynomialBasisFamily.mapRing b G)).interpretationPullback i).val.coefficients =
      (L.changeBasis (fun s => G (i.onSort s))).val.coefficients.map b := by
  dsimp only
  erw [SheafPolynomialModel.toSpecNaturalModel_pullback e (M.toBounded e.toSheaf bounded) frame b,
    M.toSpecNaturalModel_boundedInterpretationPullback i d e bounded fits frame]
  exact polynomial_chart_coefficients i _ G b

end SHIGURE.Transport
