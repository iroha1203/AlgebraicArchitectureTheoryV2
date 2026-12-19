import Formal.SHIGURE.Part5.Transport.SolutionEndpoint

/-!
# 定理14.10　始域固定・終域固定の条件付き解族

## Implementation notes

意味射上の比較と原始式の可換性を使い、定義8.1 の記録から
構成8.8 の二つの引き戻しまでをつなぐ。選んだ端点と同定が
評価の入力に残っている。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k i' k' m n
noncomputable section
namespace SHIGURE.Transport.Solution

variable {S : RuleShape.{u}} {R R' : RuleData.{u,v} S}
    [Groupoid.{w} (R.Data S.outputType)] [Groupoid.{w} (R'.Data S.outputType)]
    {W : Witness S} {H : Rules.{u,v,w,z} R W} {H' : Rules.{u,v,w,z} R' W}
    (r : Reading H H')
    {A : Type i} [Category.{k} A] {A' : Type i'} [Category.{k'} A']
    {Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid A}
    {Φ' : AdmissibleGroupoid R' H'.Q ⥤ ChangeGroupoid A'} (F : A ⥤ A')
    (κ : r.admitted ⋙ Φ' ≅ Φ ⋙ mapChanges F)
    (p : EndpointChoice) (a : ModelGroupoid A)
    {E : Type m} {E' : Type n} {t : Formula (RecordEndpointFiber Φ p a) E}
    {t' : Formula (RecordEndpointFiber Φ' p (F.core.obj a)) E'} {j : E → E'}
    {V : Set E} {V' : Set E'} (h : Formula.Respects (r.marked F κ p a) t t' j)
    (v : Set.MapsTo j V V')

namespace Reading

include h in
/-- 同定の輸送を明示した評価輸送式。 -/
theorem evaluate (x : RecordEndpointFiber Φ p a) :
    t'.eval (endpointFiberObj _ _ (r.admitted.obj x.fst)
      ((r.endpoint F κ p).app x.fst ≪≫ F.core.mapIso x.iso)) = j (t.eval x) :=
  (congrArg t'.eval (r.marked_obj F κ p a x).symm).trans (h.eval_map x)

/-- 定理14.10 の関手。比較射にも生記録上の作用を施す。 -/
def solutions : Fiber t V ⥤ Fiber t' V' := transport h v

/-- 記録の像と値の像はそれぞれ指定された成分写像に従う。 -/
theorem solutions_obj (x : Fiber t V) :
    ((r.solutions F κ p a h v).obj x).fst.fst.obj = r.θ.onData S.outputType x.fst.fst.obj ∧
    ((r.solutions F κ p a h v).obj x).fst.iso =
      (r.endpoint F κ p).app x.fst.fst ≪≫ F.core.mapIso x.fst.iso ∧
    ((r.solutions F κ p a h v).obj x).snd.as.val = j x.snd.as.val :=
  ⟨r.admitted_obj _,r.marked_iso F κ p a _,transport_value h v x⟩

/-- 証人も解に残り、対は成分ごとに運ばれる。 -/
theorem solutions_witness (x : Fiber t V) :
    H'.witness ((r.solutions F κ p a h v).obj x).fst.fst.obj =
      W.map r.θ (H.witness x.fst.fst.obj) := r.witnesses _

/-- 比較射の生記録への射影。 -/
theorem solutions_map {x y : Fiber t V} (f : x ⟶ y) :
    ((r.solutions F κ p a h v).map f).fst.fst.hom = r.comparisons.send f.fst.fst.hom :=
  r.admitted_map _

/-- 定理14.10。両圏同値と二条件の反映から同じ解族関手の圏同値性を得る。 -/
theorem solutions_equivalence [r.raw.IsEquivalence] [F.IsEquivalence]
    (reflectQ : ∀ c, r.θ.onData S.outputType c ∈ H'.Q S.outputType → c ∈ H.Q S.outputType)
    (reflectV : ∀ x, j (t.eval x) ∈ V' → t.eval x ∈ V) :
    (r.solutions F κ p a h v).IsEquivalence := by
  letI := r.admitted_equivalence reflectQ
  letI : F.core.IsEquivalence := (inferInstance : F.asEquivalence.core.functor.IsEquivalence)
  exact transport_equivalence h v reflectV

end Reading
end SHIGURE.Transport.Solution
