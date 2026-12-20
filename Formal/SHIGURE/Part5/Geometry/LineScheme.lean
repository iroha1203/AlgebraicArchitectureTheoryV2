import Formal.SHIGURE.Part5.Geometry.LineRing
import Formal.SHIGURE.Part2.Marked.MarkedScheme
import Formal.SHIGURE.Part2.AffineFoundations
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-!
# 定理D.3　生成元付き実現スキームと有限表示代数のスペクトラム

## Implementation notes

指定生成元の基底条件で第6章の実現スキーム全体が単一のチャートになる。
単一のチャートと示す前にアフィンと仮定すると非アフィン試験スキームでの
同定が残るので、貼り合わせで使った実際の開埋込みが同型であることから始める。
構造射の保存には係数環上の代数同型を使う。
-/

open CategoryTheory AlgebraicGeometry SHIGURE.RealizationFamilies.Marked MvPolynomial
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Line

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] {m q : ℕ}
  (P : Algebra.Presentation k A (Fin m) (Fin q))

/-- 定理D.3 の一つの sort は有限であり、構成6.4 のチャートの貼り合わせを使える。 -/
scoped instance finiteSort (m : ℕ) : Finite (signature.{u} m).SortType :=
  inferInstanceAs (Finite PUnit.{u+1})

/-- 定理D.3 の一列チャート以外の選択はない。 -/
theorem chart_eq (J : ChartIndex (sig := signature.{u} m) (rank m) (rank m)) :
    J = chart m := by
  funext s
  apply OrderEmbedding.range_inj.mp
  rw [Set.range_eq_univ.mpr (Finite.surjective_of_injective (J s).injective),
    Set.range_eq_univ.mpr (Finite.surjective_of_injective (chart m s).injective)]

/-- 定理D.3 で第6章の原始表示の構成6.4 のチャートは実現全体を覆う。 -/
def inclusionIso :
    Over.mk (chartBase (presentation P.relation) (rank m) (rank m) (chart m)) ≅
      Over.mk (markedSchemeBase (presentation P.relation) (rank m) (rank m)) := by
  let f := chartInclusion (presentation P.relation) (rank m) (rank m) (chart m)
  haveI : IsOpenImmersion f := inferInstanceAs
    (IsOpenImmersion ((markedGlueData (presentation P.relation) (rank m) (rank m)).ι (chart m)))
  haveI : Surjective f := by
    refine ⟨fun x => ?_⟩
    obtain ⟨J, y, hy⟩ :=
      (markedGlueData (presentation P.relation) (rank m) (rank m)).ι_jointly_surjective x
    have hJ := chart_eq J
    subst J
    exact ⟨y, hy⟩
  haveI : IsIso f := (isIso_iff_isOpenImmersion_and_surjective f).mpr
    ⟨inferInstance, inferInstance⟩
  exact Over.isoMk (asIso f) (chartInclusion_base _ _ _ _)

/-- 定理D.3 の生成元付き実現スキームは、同じ有限表示の Spec A と Spec k 上で同型。 -/
def schemeIso :
    Over.mk (markedSchemeBase (presentation P.relation) (rank m) (rank m)) ≅
      specOver (k := k) A :=
  (inclusionIso P).symm ≪≫ Over.isoMk
    (Scheme.Spec.mapIso (chartRingEquiv P).symm.toRingEquiv.toCommRingCatIso.op)
    (Over.w (specOverMap (chartRingEquiv P).symm.toAlgHom))

/-- 定理D.3 の座標環から実現スキームへの射。指定生成元を選んだチャートの係数写像を明示する。 -/
theorem schemeIso_inv_left :
    (schemeIso P).inv.left = Spec.map (CommRingCat.ofHom (chartRingEquiv P).toRingHom) ≫
      chartInclusion (presentation P.relation) (rank m) (rank m) (chart m) := rfl

end SHIGURE.Diagnostic.Line
