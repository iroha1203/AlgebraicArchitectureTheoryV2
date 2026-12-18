import Formal.SHIGURE.Part5.Transport.TensorGraph
import Formal.SHIGURE.Part2.Families.AffineLawCoefficientComparison

/-!
# 定理14.2　テンソル式による翻訳と係数変更の単位・合成

## Implementation notes

翻訳の型は全域操作と量の代入に依存する。代入だけの等号では関係と部分操作の
グラフを比較できないため、代入と翻訳の依存対を構文上で同定する。この同定から
同じ図式でのグラフの機能性を双方向に移し、復元した値を含む引き戻しを比較する。
図式自体の係数拡大を伴わないので、部分加群の包含に関する仮定は要らない。
-/

universe u
namespace SHIGURE.Transport.TensorClause
open TensorRealization TensorDomainStructure SemanticChanges.TensorTheory

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  {P Q : Signature.{u}} {σ : P.SortType → Q.SortType} {X Y : Space P Q}

/-- 定理14.2 の線形項に対する単位則。テンソル式の節では第4章の係数代入を用いる。 -/
theorem Term.change_id (f : Term k σ X Y) : f.change (RingHom.id k) = f := by
  induction f <;> simp_all only [Term.change, RingHom.id_apply,
    RealizationFamilies.tensorExpression_mapScalars_id]

/-- 定理14.2 の線形項の合成則。スカラー倍に現れる係数を合成環射で送る。 -/
theorem Term.change_comp (f : Term k σ X Y) (b : k →+* R) (c : R →+* S) :
    (f.change b).change c = f.change (c.comp b) := by
  induction f <;> simp_all only [Term.change, RingHom.comp_apply,
    RealizationFamilies.tensorExpression_mapScalars_comp]

/-- 定理14.2 の関係とグラフの式に対する単位則。核・像・逆像の項にも適用する。 -/
theorem Constraint.change_id (p : Constraint k σ X) : p.change (RingHom.id k) = p := by
  induction p <;> simp_all only [Constraint.change, Term.change_id]

/-- 定理14.2 の関係とグラフの式に対する合成則。評価する図式に依存しない。 -/
theorem Constraint.change_comp (p : Constraint k σ X) (b : k →+* R) (c : R →+* S) :
    (p.change b).change c = p.change (c.comp b) := by
  induction p <;> simp_all only [Constraint.change, Term.change_comp]

namespace Translation

variable {i j : SemanticChanges.TensorTheory.Substitution k P Q}

/-- 代入の同定に加えて関係とグラフの式を同定すれば、翻訳の依存対が一致する。 -/
private theorem sigma_ext {a : Translation i} {b : Translation j} (e : i = j)
    (hr : HEq a.rel b.rel) (hg : HEq a.graph b.graph) :
    Sigma.mk (β := Translation) i a = ⟨j, b⟩ := by
  subst j
  cases a
  cases b
  cases hr
  cases hg
  rfl

/-- 同一の翻訳について、グラフの第一射影の単射性をどちらの表示でも検査できる。 -/
private theorem unique_congr {a : Translation i} {b : Translation j}
    (e : Sigma.mk (β := Translation) i a = ⟨j, b⟩) (A : Diagrams k Q) :
    (∀ p, Function.Injective (project ((a.graph p).eval A))) ↔
      ∀ p, Function.Injective (project ((b.graph p).eval A)) := by
  obtain ⟨rfl, h⟩ := Sigma.mk.inj e
  cases eq_of_heq h
  rfl

/-- 翻訳の依存対の等号を、グラフから復元した部分操作も含む図式の等号に移す。 -/
private theorem reduct_congr {a : Translation i} {b : Translation j}
    (e : Sigma.mk (β := Translation) i a = ⟨j, b⟩) (A : Diagrams k Q)
    (h : ∀ p, Function.Injective (project ((a.graph p).eval A)))
    (g : ∀ p, Function.Injective (project ((b.graph p).eval A))) :
    a.reduct A h = b.reduct A g := by
  obtain ⟨rfl, he⟩ := Sigma.mk.inj e
  cases eq_of_heq he
  rfl

variable (d : Translation i)

/-- 定理14.2 の単位則。全域操作・量の係数と関係・グラフの式を同時に固定する。 -/
theorem change_id :
    Sigma.mk (β := Translation) _ (d.change (algebraMap k k)) = ⟨i, d⟩ := by
  refine sigma_ext (subst_ext rfl ?_ ?_) ?_ ?_
  · exact heq_of_eq (funext fun f => RealizationFamilies.tensorExpression_mapScalars_id (i.total f))
  · exact heq_of_eq (funext fun q => RealizationFamilies.tensorExpression_mapScalars_id (i.quantity q))
  · exact heq_of_eq (funext fun r => (d.rel r).change_id)
  · exact heq_of_eq (funext fun p => (d.graph p).change_id)

/-- 定理14.2 の合成則。第7章の代入と同じ合成環射を関係・グラフの式にも適用する。 -/
theorem change_comp (b : k →+* R) (c : R →+* S) :
    Sigma.mk (β := Translation) _ ((d.change b).change c) = ⟨_, d.change (c.comp b)⟩ :=
  sigma_ext (mapScalars_tower i b c)
    (heq_of_eq (funext fun r => (d.rel r).change_comp b c))
    (heq_of_eq (funext fun p => (d.graph p).change_comp b c))

/-- 定理14.2 の係数単位で、元の値グラフの機能性を変更後にも使える。 -/
theorem unique_change_id (A : Diagrams k Q) :
    (∀ p, Function.Injective (project (((d.change (algebraMap k k)).graph p).eval A))) ↔
      ∀ p, Function.Injective (project ((d.graph p).eval A)) :=
  unique_congr d.change_id A

/-- 定理14.2 の係数単位での引き戻し。機能性の両証明は互いに導ける。 -/
theorem reduct_change_id (A : Diagrams k Q)
    (h : ∀ p, Function.Injective (project (((d.change (algebraMap k k)).graph p).eval A)))
    (g : ∀ p, Function.Injective (project ((d.graph p).eval A))) :
    (d.change (algebraMap k k)).reduct A h = d.reduct A g :=
  reduct_congr d.change_id A h g

variable (R) [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]

/-- 定理14.2 の二段の係数変更。合成環射を塔の構造射と同定する。 -/
theorem change_pair :
    Sigma.mk (β := Translation) _ ((d.change (algebraMap k R)).change (algebraMap R S)) =
      ⟨_, d.change (algebraMap k S)⟩ :=
  (d.change_comp (algebraMap k R) (algebraMap R S)).trans
    (congrArg (fun b : k →+* S => Sigma.mk (β := Translation) _ (d.change b))
      (IsScalarTower.algebraMap_eq k R S).symm)

/-- 二段の交換の終域で、合成環射でのグラフの機能性を逐次変更の側へも移せる。 -/
theorem unique_change_pair (A : Diagrams S Q) :
    (∀ p, Function.Injective (project
      ((((d.change (algebraMap k R)).change (algebraMap R S)).graph p).eval A))) ↔
      ∀ p, Function.Injective (project (((d.change (algebraMap k S)).graph p).eval A)) :=
  unique_congr (d.change_pair R (S := S)) A

/-- 定理14.2 の二段の係数変更の後、同じ図式を引き戻す二つの翻訳を比較する。
両側の機能性は `unique_change_pair` により一方から導ける。 -/
theorem reduct_change_pair (A : Diagrams S Q)
    (h : ∀ p, Function.Injective (project
      ((((d.change (algebraMap k R)).change (algebraMap R S)).graph p).eval A)))
    (g : ∀ p, Function.Injective (project (((d.change (algebraMap k S)).graph p).eval A))) :
    ((d.change (algebraMap k R)).change (algebraMap R S)).reduct A h =
      (d.change (algebraMap k S)).reduct A g :=
  reduct_congr (d.change_pair R (S := S)) A h g

variable (S) {U : Type u} [CommRing U] [Algebra k U] [Algebra S U] [IsScalarTower k S U]

/-- 定理14.2 の三段の係数変更。最初の二段の同定を第三の環射に沿って移す。 -/
theorem change_triple :
    Sigma.mk (β := Translation) _
      (((d.change (algebraMap k R)).change (algebraMap R S)).change (algebraMap S U)) =
      ⟨_, d.change (algebraMap k U)⟩ :=
  (congrArg (fun a : Σ j : SemanticChanges.TensorTheory.Substitution S P Q, Translation j =>
      Sigma.mk (β := Translation) _ (a.2.change (algebraMap S U)))
    (d.change_pair R (S := S))).trans (d.change_pair S (S := U))

/-- 三段の交換の終域で、合成環射でのグラフの機能性を逐次変更の側へも移せる。 -/
theorem unique_change_triple (A : Diagrams U Q) :
    (∀ p, Function.Injective (project
      (((((d.change (algebraMap k R)).change (algebraMap R S)).change (algebraMap S U)).graph p).eval A))) ↔
      ∀ p, Function.Injective (project (((d.change (algebraMap k U)).graph p).eval A)) :=
  unique_congr (d.change_triple R S (U := U)) A

/-- 定理14.2 の三段の係数変更の後、各部分操作の値を含む引き戻しを同定する。
両側の機能性は `unique_change_triple` により一方から導ける。 -/
theorem reduct_change_triple (A : Diagrams U Q)
    (h : ∀ p, Function.Injective (project
      (((((d.change (algebraMap k R)).change (algebraMap R S)).change (algebraMap S U)).graph p).eval A)))
    (g : ∀ p, Function.Injective (project (((d.change (algebraMap k U)).graph p).eval A))) :
    (((d.change (algebraMap k R)).change (algebraMap R S)).change (algebraMap S U)).reduct A h =
      (d.change (algebraMap k U)).reduct A g :=
  reduct_congr (d.change_triple R S (U := U)) A h g

end Translation
end SHIGURE.Transport.TensorClause
