import Formal.SHIGURE.Part5.Transport.IntertwiningIdentity
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalModelCategory

/-!
# 構成14.10c　恒等翻訳に沿う原始構造の比較の合成

## Implementation notes

元の Law を満たすかにかかわらず、各頂点の原始構造を同じシグネチャで Law のない
理論の自然なモデルとして扱う。恒等翻訳に沿う自然な線形族はこの圏の射であり、
圏の合成はすべての係数代数における線形写像の合成を与える。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Intertwining

variable {k R : Type u} [CommRing k] [CommRing R]

/-- 構成14.10c の原始構造の保存則。恒等翻訳で操作と量を保存する二つの線形族を、
Law のない理論の自然なモデルの射として合成する。 -/
theorem preserves_comp {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m : T.signature.SortType → ℕ} {A B C : NaturalStructure R T.signature m}
    {H G : NaturalLinearStateFamily R id m m}
    (hf : StructureLinearPreservesAll (Interpretation.identity T) A B H)
    (hg : StructureLinearPreservesAll (Interpretation.identity T) B C G) :
    StructureLinearPreservesAll (Interpretation.identity T) A C (G.comp H) := by
  letI : IsEmpty (freeTheory T).signature.Rel := ‹IsEmpty T.signature.Rel›
  letI : IsEmpty (freeTheory T).signature.Partial := ‹IsEmpty T.signature.Partial›
  let M (X : NaturalStructure R T.signature m) : NaturalModels R (freeTheory T) :=
    ⟨m, X, by intro K _ _ l; exact PEmpty.elim l⟩
  let t := Interpretation.identity (freeTheory T)
  let f : M A ⟶ M B :=
    ⟨H, (structureLinearPreservesAll_models_iff t (M A).2 (M B).2 H).mp hf⟩
  let g : M B ⟶ M C :=
    ⟨G, (structureLinearPreservesAll_models_iff t (M B).2 (M C).2 G).mp hg⟩
  exact (structureLinearPreservesAll_models_iff t (M A).2 (M C).2 (G.comp H)).mpr
    (f ≫ g).property

/-- 定義8.1 の翻訳を恒等に固定すると、原始構造の比較は任意の生記録上で合成できる。
全ベクトルでの同定により、合成した線形族は元の比較行列の積を実現する。 -/
theorem primitive_trans (P : PolynomialDiagramSpec k) {x y z : Raw (single P) R}
    {f : Label (single P) R x.index y.index} {g : Label (single P) R y.index z.index}
    (hf : Primitive (sameTerms P) x y f) (hg : Primitive (sameTerms P) y z g) :
    Primitive (sameTerms P) x z (f.trans g) := by
  intro v
  obtain ⟨H,hH,eH⟩ := hf v
  obtain ⟨G,hG,eG⟩ := hg v
  refine ⟨G.comp H, preserves_comp (T := (theory _ x.index v).obj) hH hG, ?_⟩
  intro K _ _ s a
  rw [act_trans, Function.comp_apply, eH]
  exact eG K _ _

end SHIGURE.Transport.Constraint.Intertwining
